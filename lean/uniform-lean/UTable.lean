import UNat

namespace HardRank

namespace V
theorem list_bound (l : List V) (b : Nat) (h : ∀ t ∈ l, t.weight ≤ b) :
    (list l).weight ≤ 2 + l.length * (1+b) := by
  induction l with
  | nil => simp [list]
  | cons x xs ih =>
    have he := h x (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    simp only [list,weight_pair,List.length_cons,Nat.succ_mul]
    omega

theorem right_drop (l : List V) (i : Nat) :
    (list (l.drop i)).right = list (l.drop (i+1)) := by
  rw [show l.drop (i+1) = (l.drop i).drop 1 by rw [List.drop_drop]]
  cases l.drop i <;> rfl

theorem drop_weight (l : List V) (i : Nat) : (list (l.drop i)).weight ≤ (list l).weight := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← right_drop]
    apply Nat.le_trans _ ih
    cases list (l.drop i) <;> simp [right]

def tab {k : Nat} (e : Fin k → V) := list (List.ofFn e)

theorem tab_weight {k : Nat} {e : Fin k → V} (b : Nat) (h : ∀ i, (e i).weight ≤ b) :
    (tab e).weight ≤ 2 + k * (1+b) := by
  simpa only [tab,List.length_ofFn] using list_bound (List.ofFn e) b (by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact h i)

theorem tab_get {k : Nat} (e : Fin k → V) (i : Fin k) :
    (list ((List.ofFn e).drop i.val)).left = e i := by
  rw [List.drop_eq_getElem_cons (by simp),list,left_pair,List.getElem_ofFn]

theorem tab_word {k : Nat} (e : Fin k → Bool) :
    tab (fun i => bit (e i)) = word (List.ofFn e) := by
  simp only [word, List.map_ofFn, tab, Function.comp_def]

end V

variable {X : Type} {A : View X} {n : X → Nat}

/-- Uniform access to an element, even if its range depends on the input. -/
def Elements (A : View X) {n : X → Nat} (e : (x : X) → Fin (n x) → V) :=
  ∀ {Y : Type} {B : View Y} {u : Y → X} (i : (y : Y) → Fin (n (u y))),
    Access A B u → NatCan B (fun y => (i y).val) → Can B (fun y => e (u y) (i y))

theorem Elements.bound {e : (x : X) → Fin (n x) → V}
    (h : Elements A e) (hn : Small A.size n) :
    ∃ p : Budget, ∀ x i, (e x i).weight ≤ p.eval (A.size x) := by
  let Y := (x : X) × Fin (n x)
  let u : Y → X := Sigma.fst
  let B : View Y := ⟨fun y => A.size (u y),
    fun y => .pair (A.data (u y)) (.num y.snd.val), by
      apply ((((Small.const _ 1).add A.small).add (hn.add (Small.const _ 2))).lift u).le
      intro y
      simp only [V.weight_pair,V.weight_num]
      have : y.snd.val < n (u y) := y.snd.isLt
      omega⟩
  obtain ⟨p,hp⟩ := (h (B:=B) (u:=u) (fun y => y.snd)
    ⟨.input _,B.arg.left⟩ B.arg.right).size
  exact ⟨p,fun x i => hp ⟨x,i⟩⟩

namespace Can

theorem drop {l : X → List V} (hl : Can A fun x => V.list (l x)) (hn : NatCan A n) :
    Can A fun x => V.list ((l x).drop (n x)) := by
  apply iterate hn (fun x i => V.list ((l x).drop i)) _ hl.size
  · exact fun x i _ => V.drop_weight (l x) i
  · intro Y B u i _ _ hs _
    exact hs.right.cong fun y => V.right_drop _ _
  · exact hl.cong fun x => by simp

theorem tab_get {e : (x : X) → Fin (n x) → V} (he : Can A fun x => V.tab (e x))
    (i : (x : X) → Fin (n x)) (hi : NatCan A fun x => (i x).val) :
    Can A fun x => e x (i x) :=
  (drop (l:=fun x => List.ofFn (e x)) he hi).left.cong fun x => V.tab_get _ (i x)

theorem elements {e : (x : X) → Fin (n x) → V} (he : Can A fun x => V.tab (e x)) :
    Elements A e := by
  intro Y B u i a hi
  exact tab_get (e:=fun y => e (u y)) (he.pull a) i hi

/-- Tabulate backwards so that each iteration only needs cons. The proof of
    polynomial time derives a uniform bound for every intermediate suffix. -/
theorem tab (hn : NatCan A n) (e : (x : X) → Fin (n x) → V) (he : Elements A e) :
    Can A (fun x => V.tab (e x)) := by
  obtain ⟨q,hq⟩ := he.bound hn.size
  let st (x : X) (i : Nat) := V.list ((List.ofFn (e x)).drop (n x - i))
  have hz : Can A fun x => st x 0 := by
    apply Can.cong (A.lit 0)
    intro x
    unfold st
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl
  have cost := (Small.const A.size 2).add
    (hn.size.mul ((Small.const _ 1).add (Small.eval A.size q)))
  have inv : ∀ x i, i < n x → (st x i).weight ≤ 2 + n x * (1 + q.eval (A.size x)) :=
    fun x i _ => Nat.le_trans (V.drop_weight _ _) (V.tab_weight _ (hq x))
  suffices h : Can A (fun x => st x (n x)) by
    exact h.cong fun x => by simp [st,V.tab]
  apply iterate hn st hz cost inv
  intro Y B u i a hi hs hlt
  let j (y : Y) : Fin (n (u y)) := ⟨n (u y) - (i y + 1), by have := hlt y; omega⟩
  have hj := he j a ((hn.pull a).sub hi.inc)
  apply (hj.pair hs).cong
  intro y
  have E : n (u y) - i y = n (u y) - (i y + 1) + 1 := by have := hlt y; omega
  unfold st
  rw [E,List.drop_eq_getElem_cons (l:=List.ofFn (e (u y))) (i:=n (u y) - (i y + 1))
    (by simp only [List.length_ofFn]; exact (j y).isLt)]
  rw [List.getElem_ofFn]
  rfl

end Can
end HardRank
#print axioms HardRank.Can.tab
#print axioms HardRank.Can.tab_get
