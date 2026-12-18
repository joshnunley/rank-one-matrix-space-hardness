import URegister
namespace HardRank.Stack

def unary (n : Nat) := List.replicate n true

@[simp] theorem unary_len (n : ℕ) : (unary n).length = n := List.length_replicate
theorem unary_succ (n : ℕ) : unary (n+1) = true :: unary n := List.replicate_succ

theorem num_bits (n : ℕ) : (V.num n).bits = false :: (unary n ++ [false]) := rfl

def scanDigits := Code.loop .a .one (pop .a ;;ₛ push .c true)
def scanPair := pop .a ;;ₛ push .c true ;;ₛ push .e true
def scanNum := pop .a ;;ₛ push .c false ;;ₛ scanDigits ;;ₛ pop .a ;;ₛ push .c false ;;ₛ pop .e
def scanBody := Code.test .a .one scanPair scanNum
def scan := push .e true ;;ₛ Code.loop .e .full scanBody

theorem digits (n : ℕ) (a c e : Word) :
    Runs scanDigits ⟨unary n ++ false::a,[],c,[],e⟩
      ⟨false::a,[],(unary n).reverse ++ c,[],e⟩ (3*n+1) := by
  induction n generalizing c with
  | zero => exact .done rfl
  | succ n ih =>
    simp only [unary_succ,List.cons_append,List.reverse_cons,List.append_assoc]
    have hp : Runs (pop .a ;;ₛ push .c true) ⟨true :: (unary n ++ false::a),[],c,[],e⟩
        ⟨unary n ++ false::a,[],true::c,[],e⟩ 2 :=
      (Runs.edit .a .pop).seq (Runs.edit .c (.push true))
    exact (Runs.step (r:=.a) (f:=.one) rfl hp (ih _)).le (by omega)

/-- The fifth stack counts pending subtrees. Move one complete prefix
    into the third stack in reverse order, leaving the suffix untouched. -/
theorem subtree (v : V) (a c e : Word) : Segment .e .full scanBody
    ⟨v.bits ++ a,[],c,[],true::e⟩ ⟨a,[],v.bits.reverse ++ c,[],e⟩ (5*v.weight) := by
  induction v generalizing a c e with
  | num n =>
    have hp : Runs scanNum ⟨(V.num n).bits ++ a,[],c,[],true::e⟩
        ⟨a,[],(V.num n).bits.reverse ++ c,[],e⟩ (1+(1+((3*n+1)+(1+(1+1))))) := by
      simp only [num_bits,List.cons_append,List.append_assoc,
        List.reverse_cons,List.reverse_append]
      exact (Runs.edit .a .pop).seq ((Runs.edit .c (.push false)).seq
        ((digits n a (false::c) (true::e)).seq
          ((Runs.edit .a .pop).seq ((Runs.edit .c (.push false)).seq (Runs.edit .e .pop)))))
    have hs : Runs scanBody ⟨(V.num n).bits ++ a,[],c,[],true::e⟩ _ _ :=
      .no rfl hp
    exact (Segment.once (r:=.e) (f:=.full) rfl hs).le (by simp; omega)
  | pair x y hx hy =>
    have hp : Runs scanPair ⟨(V.pair x y).bits ++ a,[],c,[],true::e⟩
        ⟨x.bits ++ (y.bits ++ a),[],true::c,[],true::true::e⟩ 3 := by
      simp only [V.bits,List.cons_append,List.append_assoc]
      exact (Runs.edit .a .pop).seq ((Runs.edit .c (.push true)).seq (Runs.edit .e (.push true)))
    have hs : Runs scanBody ⟨(V.pair x y).bits ++ a,[],c,[],true::e⟩ _ _ := .yes rfl hp
    have h1 := Segment.trans (Segment.once (r:=.e) (f:=.full) rfl hs)
      (hx (y.bits ++ a) (true::c) (true::e))
    have h2 := Segment.trans h1 (hy a (x.bits.reverse ++ true::c) e)
    simp only [V.bits,List.reverse_cons,List.reverse_append,List.append_assoc,List.cons_append] at h2 ⊢
    exact Segment.le h2 (by simp; omega)

theorem scanned (v : V) (a : Word) : Runs scan (clean (v.bits ++ a))
    ⟨a,[],v.bits.reverse,[],[]⟩ (5*v.weight+2) := by
  have h := Segment.close (subtree v a [] []) rfl
  rw [List.append_nil] at h
  exact ((Runs.edit .e (.push true) (s:=clean (v.bits ++ a))).seq h).le (by omega)

end HardRank.Stack

#print axioms HardRank.Stack.scanned
