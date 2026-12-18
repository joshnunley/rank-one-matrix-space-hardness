import UFixed

noncomputable section
namespace HardRank

def Numbering.mat {K : Type} (r : Numbering K) {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) K) := V.tab fun i => r.vec (H i)

theorem Numbering.mat_bound {K : Type} (r : Numbering K) {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) K) :
    (r.mat H).weight ≤ 2+m*(1+(2+n*(1+(r.card+2)))) :=
  V.tab_weight _ fun i => r.vec_bound (H i)

variable {X Y : Type} {A : View X} {B : View Y} {u : Y → X} {n m : X → ℕ}
    {K : X → Type} {r : (x : X) → Numbering (K x)}
    {H : (x : X) → Matrix (Fin (m x)) (Fin (n x)) (K x)}

def Mat (A : View X) (r : (x : X) → Numbering (K x)) {m n : X → ℕ}
    (H : (x : X) → Matrix (Fin (m x)) (Fin (n x)) (K x)) :=
  Can A (fun x => (r x).mat (H x))

theorem Mat.can (h : Mat A r H) : Can A (fun x => (r x).mat (H x)) := h

theorem Mat.pull (h : Mat A r H) (a : Access A B u) :
    Mat B (fun y => r (u y)) (fun y => H (u y)) := h.can.pull a

theorem Mat.row (h : Mat A r H) (i : (x : X) → Fin (m x)) (hi : NatCan A fun x => (i x).val) :
    Vector A r (fun x => H x (i x)) :=
  Can.tab_get (e:=fun x i => (r x).vec (H x i)) h.can i hi

theorem Mat.get (h : Mat A r H) (i : (x : X) → Fin (m x)) (j : (x : X) → Fin (n x))
    (hi : NatCan A fun x => (i x).val) (hj : NatCan A fun x => (j x).val) :
    Elem A r (fun x => H x (i x) (j x)) := (h.row i hi).get j hj

theorem Mat.tab (hm : NatCan A m) (hn : NatCan A n)
    (H : (x : X) → Matrix (Fin (m x)) (Fin (n x)) (K x))
    (he : ∀ {Y : Type} {B : View Y} {u : Y → X}
      (i : (y : Y) → Fin (m (u y))) (j : (y : Y) → Fin (n (u y))),
      Access A B u → NatCan B (fun y => (i y).val) → NatCan B (fun y => (j y).val) →
        Elem B (fun y => r (u y)) (fun y => H (u y) (i y) (j y))) : Mat A r H := by
  apply Can.tab hm (fun x i => (r x).vec (H x i))
  intro Y B u i a hi
  apply Vector.tab (hn.pull a) (fun y => H (u y) (i y)) (r:=fun y => r (u y))
  intro Z C v j b hj
  exact he (fun z => i (v z)) j (a.trans b) (hi.pull b) hj

theorem Mat.iterate {k : X → ℕ} (hm : NatCan A m) (hn : NatCan A n) (hk : NatCan A k)
    (hcard : NatCan A (fun x => (r x).card))
    (st : (x : X) → ℕ → Matrix (Fin (m x)) (Fin (n x)) (K x))
    (hz : Mat A r (fun x => st x 0))
    (step : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : Y → ℕ}, Access A B u → NatCan B i →
      Mat B (fun y => r (u y)) (fun y => st (u y) (i y)) → (∀ y, i y < k (u y)) →
      Mat B (fun y => r (u y)) (fun y => st (u y) (i y+1))) :
    Mat A r (fun x => st x (k x)) := by
  have b := (A.lit 2).add (hm.mul ((A.lit 1).add ((A.lit 2).add
    (hn.mul ((A.lit 1).add (hcard.add (A.lit 2)))))))
  exact Can.iterate hk (fun x i => (r x).mat (st x i)) hz.can b.size
    (fun x _ _ => (r x).mat_bound _) step

theorem Test.casesElem {P : X → Prop} {f : (x : X) → K x} (h : Test A P)
    (hp : Elem (A.via (Subtype.val : {x // P x} → X)) (fun x => r x.val) (fun x => f x.val))
    (hq : Elem (A.via (Subtype.val : {x // ¬P x} → X)) (fun x => r x.val) (fun x => f x.val)) :
    Elem A r f := h.split (v:=fun x => (r x).rep (f x)) hp.can hq.can

theorem Elem.sumCases (hm : NatCan A m)
    (i : (x : X) → Fin (m x + n x)) (hi : NatCan A fun x => (i x).val)
    (f : (x : X) → Fin (m x) ⊕ Fin (n x) → K x)
    (left : ∀ {Y : Type} {B : View Y} {u : Y → X} (j : (y : Y) → Fin (m (u y))),
      Access A B u → NatCan B (fun y => (j y).val) →
      Elem B (fun y => r (u y)) (fun y => f (u y) (.inl (j y))))
    (right : ∀ {Y : Type} {B : View Y} {u : Y → X} (j : (y : Y) → Fin (n (u y))),
      Access A B u → NatCan B (fun y => (j y).val) →
      Elem B (fun y => r (u y)) (fun y => f (u y) (.inr (j y)))) :
    Elem A r (fun x => f x (finSumFinEquiv.symm (i x))) := by
  apply (Test.lt hi hm).casesElem
  · let Y := {x // (i x).val < m x}
    let a := A.access (Subtype.val : Y → X)
    let j (y : Y) : Fin (m y.val) := ⟨(i y.val).val,y.property⟩
    apply (left j a (hi.pull a)).cong
    intro y
    apply congrArg (f y.val)
    apply finSumFinEquiv.injective
    rw [finSumFinEquiv.apply_symm_apply,finSumFinEquiv_apply_left]
    rfl
  · let Y := {x // ¬(i x).val < m x}
    let a := A.access (Subtype.val : Y → X)
    let j (y : Y) : Fin (n y.val) := ⟨(i y.val).val - m y.val, by
      have := (i y.val).isLt; have := y.property; omega⟩
    apply (right j a ((hi.pull a).sub (hm.pull a))).cong
    intro y
    apply congrArg (f y.val)
    apply finSumFinEquiv.injective
    rw [finSumFinEquiv.apply_symm_apply,finSumFinEquiv_apply_right]
    apply Fin.ext
    exact Nat.add_sub_of_le (le_of_not_gt y.property)

theorem NatCan.unpair (hn : NatCan A n)
    (i : (x : X) → Fin (m x * n x)) (hi : NatCan A fun x => (i x).val) :
    NatCan A (fun x => (finProdFinEquiv.symm (i x)).1.val) ∧
    NatCan A (fun x => (finProdFinEquiv.symm (i x)).2.val) :=
  ⟨hi.div hn,hi.mod hn⟩

end HardRank
#print axioms HardRank.Mat.iterate
#print axioms HardRank.Elem.sumCases
