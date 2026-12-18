import UFetch

namespace HardRank
variable {X : Type} {A : View X}

theorem Can.tabFixed {n : ℕ} (f : X → Fin n → V) (h : ∀ i, Can A (fun x => f x i)) :
    Can A (fun x => V.tab (f x)) := by
  induction n with
  | zero => exact A.lit 0
  | succ n ih =>
    have ht := ih (fun x j => f x j.succ) (fun j => h j.succ)
    apply ((h 0).pair ht).cong
    intro x
    simp only [V.tab,List.ofFn_succ,V.list]

theorem Can.fixedCases {I : Type} {e : Numbering I} {i : X → I}
    (hi : Elem A (fun _ => e) i) (f : X → I → V) (h : ∀ j, Can A (fun x => f x j)) :
    Can A (fun x => f x (i x)) :=
  Can.fetch (i:=fun _ => e) (f:=f) (Can.tabFixed (fun x j => f x (e.ix.symm j))
    (fun _ => h _)) hi

theorem Test.implies {P Q : X → Prop} (hp : Test A P) (hq : Test A Q) :
    Test A fun x => P x → Q x := (hp.not.or hq).cong fun _ => imp_iff_not_or.symm

variable {K : X → Type} [∀ x, Field (K x)] {r : (x : X) → Numbering (K x)}
    {n : X → ℕ} {I : X → Type} {e : (x : X) → Numbering (I x)}

theorem FieldOps.prod (h : FieldOps A r) (hn : NatCan A n)
    (f : (x : X) → Fin (n x) → K x)
    (he : ∀ {Y : Type} {B : View Y} {u : Y → X} (i : (y : Y) → Fin (n (u y))),
      Access A B u → NatCan B (fun y => (i y).val) →
        Elem B (fun y => r (u y)) (fun y => f (u y) (i y))) :
    Elem A r (fun x => ∏ i, f x i) := by
  let g (x : X) (i : ℕ) := if h : i < n x then f x ⟨i,h⟩ else 1
  let st (x : X) (i : ℕ) := ∏ j ∈ Finset.range i, g x j
  have hz : Elem A r (fun x => st x 0) := h.one.cong fun x => by simp [st]
  have hf : Elem A r (fun x => st x (n x)) := by
    apply h.iterate hn st hz
    intro Y B u i a hi hs hi'
    apply ((h.pull a).mul hs (he (fun y => ⟨i y,hi' y⟩) a hi)).cong
    intro y
    simp [st,Finset.prod_range_succ,g,hi' y]
  apply hf.cong
  intro x
  rw [show st x (n x) = _ from (Fin.prod_univ_eq_prod_range (g x) (n x)).symm]
  simp [g]

theorem FieldOps.sumEnum [∀ x, Fintype (I x)] (h : FieldOps A r)
    (hs : NatCan A (fun x => (e x).card)) (f : (x : X) → I x → K x)
    (he : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : (y : Y) → I (u y)},
      Access A B u → Elem B (fun y => e (u y)) i →
        Elem B (fun y => r (u y)) (fun y => f (u y) (i y))) :
    Elem A r (fun x => ∑ i, f x i) := by
  apply (h.sum hs (fun x j => f x ((e x).ix.symm j)) ?_).cong
  · exact fun x => Equiv.sum_comp (e x).ix.symm (f x)
  intro Y B u j a hj
  exact he a (Elem.unindex _ j hj)

end HardRank
#print axioms HardRank.FieldOps.prod
#print axioms HardRank.FieldOps.sumEnum
