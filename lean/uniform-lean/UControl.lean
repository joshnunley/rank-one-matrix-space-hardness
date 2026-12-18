import UPrimitive

namespace HardRank.Stack

def countLoop := Code.loop .a .one (pop .a ;;ₛ push .e true)
def count := Code.call value ;;ₛ pop .a ;;ₛ countLoop ;;ₛ pop .a

theorem counted (n : ℕ) (b e : Word) : Runs countLoop
    ⟨unary n ++ [false],b,[],[],e⟩ ⟨[false],b,[],[],(unary n).reverse ++ e⟩ (3*n+1) := by
  induction n generalizing e with
  | zero => exact .done rfl
  | succ n ih =>
    simp only [unary_succ,List.cons_append,List.reverse_cons,List.append_assoc]
    have h : Runs (pop .a ;;ₛ push .e true) ⟨true::(unary n ++ [false]),b,[],[],e⟩
        ⟨unary n ++ [false],b,[],[],true::e⟩ 2 :=
      (Runs.edit .a .pop).seq (.edit .e (.push true))
    exact (Runs.step (r:=.a) (f:=.one) rfl h (ih _)).le (by omega)

theorem count_ok (x : V) (b : Word) :
    Runs count ⟨x.bits,b,[],[],[]⟩ ⟨[],b,[],[],unary x.value⟩ (5*x.weight+7) := by
  have h := counted x.value b []
  rw [List.append_nil,show (unary x.value).reverse = unary x.value by simp [unary]] at h
  have hs := Runs.edit (s:=Store.mk (V.num x.value).bits b [] [] []) .a .pop
  exact ((Runs.call (value_ok x)).seq (hs.seq (h.seq (.edit .a .pop)))).le
    (by have := V.value_le x; omega)

def both (p q : Code) :=
  dup ;;ₛ p.call ;;ₛ move .a .d ;;ₛ restore ;;ₛ q.call ;;ₛ move .d .a ;;ₛ push .a true

def branch (c p q : Code) :=
  dup ;;ₛ c.call ;;ₛ count ;;ₛ restore ;;ₛ Code.test .e .full (clear .e ;;ₛ q) p

def Good (p : Prog) (c : Code) := ∀ x, ∃ n, Runs c (clean x.bits) (clean (p.run x).1.bits) n ∧
  n + 32*x.weight ≤ 100*(p.run x).2

variable {p q c : Prog} {P Q C : Code}

theorem good_both (hp : Good p P) (hq : Good q Q) : Good (.both p q) (both P Q) := by
  intro x
  obtain ⟨n,hn,en⟩ := hp x
  obtain ⟨m,hm,em⟩ := hq x
  have h1 := moveAD (a:=(p.run x).1.bits) (b:=x.bits) (c:=[]) (d:=[]) (e:=[])
  rw [List.append_nil] at h1
  have h2 := moveDA (a:=(q.run x).1.bits) (b:=[]) (c:=[]) (d:=(p.run x).1.bits.reverse) (e:=[])
  rw [List.reverse_reverse,List.length_reverse] at h2
  have h3 := h2.seq (.edit .a (.push true))
  have h4 := (restored (b:=x.bits) (d:=(p.run x).1.bits.reverse) (e:=[])).seq ((Runs.call hm).seq h3)
  refine ⟨_,(duplicate (a:=x.bits)).seq ((Runs.call hn).seq (h1.seq h4)),?_⟩
  simp only [Prog.run,V.weight_pair,V.length_bits]
  omega

theorem good_seq (hp : Good p P) (hq : Good q Q) : Good (.seq p q) (.seq P Q) := by
  intro x
  obtain ⟨_,h,e⟩ := hp x
  obtain ⟨_,h',e'⟩ := hq (p.run x).1
  exact ⟨_,h.seq h',by simp only [Prog.run]; omega⟩

theorem good_branch (hc : Good c C) (hp : Good p P) (hq : Good q Q) :
    Good (.branch c p q) (branch C P Q) := by
  intro x
  obtain ⟨k,hk,ek⟩ := hc x
  have ho := (c.run x).1.value_le
  let W := (c.run x).1
  have hs := restored (b:=x.bits) (d:=[]) (e:=unary W.value)
  have ht := (count_ok W x.bits)
  by_cases h : (c.run x).1.value = 0
  · obtain ⟨n,hn,en⟩ := hp x
    change W.value = 0 at h
    rw [h] at hs ht
    have hl : Runs (.test .e .full (clear .e ;;ₛ Q) P) (clean x.bits)
        (clean (p.run x).1.bits) (n+1) := .no rfl hn
    simp only [Prog.run,show (c.run x).1.value = 0 from h,if_true]
    refine ⟨_,(duplicate (a:=x.bits)).seq ((Runs.call hk).seq (ht.seq (hs.seq hl))),?_⟩
    simp only [W,V.length_bits]; omega
  · obtain ⟨m,hm,em⟩ := hq x
    have hpos : peek .full (unary W.value) = true := by
      change W.value ≠ 0 at h
      cases e : W.value
      · contradiction
      · rfl
    have hl := Runs.yes (r:=.e) (f:=.full) (q:=P)
      (s:=⟨x.bits,[],[],[],unary W.value⟩) hpos
      ((clearE (a:=x.bits) (b:=[]) (c:=[]) (d:=[]) (e:=unary W.value)).seq hm)
    simp only [Prog.run,if_neg h]
    refine ⟨_,(duplicate (a:=x.bits)).seq ((Runs.call hk).seq (ht.seq (hs.seq hl))),?_⟩
    simp only [W,V.length_bits,unary_len]; omega

end HardRank.Stack

#print axioms HardRank.Stack.good_both
#print axioms HardRank.Stack.good_branch
