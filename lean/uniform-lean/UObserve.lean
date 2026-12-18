import UTrim
import UCompare
import UStore

namespace HardRank
noncomputable section
open Shortening Polynomial

abbrev Arr (K : Type) (n : ℕ) := Fin n → K

def joinCoord (K : Type) [Field K] (m n : ℕ) :
    (Arr K m × Arr K n) ≃ₗ[K] Arr K (m+n) :=
  (LinearEquiv.sumPiEquivProdPi K (Fin m) (Fin n) (fun _ => K)).symm.trans
    (LinearEquiv.funCongrLeft K K finSumFinEquiv.symm)

theorem join_left {K : Type} [Field K] {m n : ℕ} (v : Arr K m × Arr K n) (i : Fin m) :
    joinCoord K m n v (Fin.castAdd n i) = v.1 i := by
  rw [← finSumFinEquiv_apply_left]
  unfold joinCoord
  change ((LinearEquiv.sumPiEquivProdPi K (Fin m) (Fin n) (fun _ => K)).symm v)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem join_right {K : Type} [Field K] {m n : ℕ} (v : Arr K m × Arr K n) (j : Fin n) :
    joinCoord K m n v (Fin.natAdd m j) = v.2 j := by
  rw [← finSumFinEquiv_apply_right]
  unfold joinCoord
  change ((LinearEquiv.sumPiEquivProdPi K (Fin m) (Fin n) (fun _ => K)).symm v)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  rw [Equiv.symm_apply_apply]; rfl

def Deck.observe {K : Type} [Field K] [Fintype K] {q d t : ℕ} [CharP K q]
    (D : Deck K) (hw : D.d = d+t+t) (hd : 0 < d) (hp : d+t+t ≤ q) :
    Observation K D.S.V (Arr K (d+t)) d t :=
  Shortening.observe hd hp
    ((D.coord.trans (LinearEquiv.funCongrLeft K K (finCongr hw.symm))).trans
      (degreeLTEquiv K (d+t+t)).symm)

variable {X : Type} {A : View X} {K : X → Type} [∀ x, Field (K x)]
    {r : (x : X) → Numbering (K x)}
    {m n d t q : X → ℕ}
    {v : (x : X) → Arr (K x) (m x) × Arr (K x) (n x)}

theorem Vector.join (hm : NatCan A m) (hn : NatCan A n)
    (hl : Vector A r (fun x => (v x).1)) (hr : Vector A r (fun x => (v x).2)) :
    Vector A r (fun x => joinCoord (K x) (m x) (n x) (v x)) := by
  apply Vector.tab (hm.add hn)
  intro Y B u i a hi
  let f (y : Y) (j : Fin (m (u y)) ⊕ Fin (n (u y))) : K (u y) :=
    Sum.elim (v (u y)).1 (v (u y)).2 j
  apply Elem.sumCases (hm.pull a) i hi f
  · intro Z C w j b hj; exact (hl.pull (a.trans b)).get j hj
  · intro Z C w j b hj; exact (hr.pull (a.trans b)).get j hj

theorem Vector.split (hm : NatCan A m) (hn : NatCan A n)
    (hv : Vector A r (fun x => joinCoord (K x) (m x) (n x) (v x))) :
    Vector A r (fun x => (v x).1) ∧ Vector A r (fun x => (v x).2) := by
  constructor
  · apply Vector.tab hm
    intro Y B u i a hi
    exact ((hv.pull a).get (fun y => Fin.castAdd (n (u y)) (i y)) hi).cong
      fun y => join_left _ _
  · apply Vector.tab hn
    intro Y B u j a hj
    exact ((hv.pull a).get (fun y => Fin.natAdd (m (u y)) (j y))
      ((hm.pull a).add hj)).cong fun y => join_right _ _

variable [∀ x, Fintype (K x)] [∀ x, CharP (K x) (q x)] {D : (x : X) → Deck (K x)}

theorem can_observe (k : FieldOps A r) (hd : NatCan A d) (ht : NatCan A t)
    (hw : ∀ x, (D x).d = d x + t x + t x) (hpos : ∀ x, 0 < d x)
    (hp : ∀ x, d x + t x + t x ≤ q x) {a : (x : X) → K x} (ha : Elem A r a) :
    MapCan A r (fun x => (D x).coord) (fun x => LinearEquiv.refl (K x) (Arr (K x) (d x+t x)))
      (fun x => ((D x).observe (hw x) (hpos x) (hp x)).see (a x)) := by
  refine ⟨((hd.add ht).add ht).cong (fun x => (hw x).symm),hd.add ht,?_⟩
  intro Y B u v b hv
  let m (y : Y) := d (u y) + t (u y)
  let n (y : Y) := m y + t (u y)
  let c (y : Y) : Arr (K (u y)) (n y) :=
    (D (u y)).coord (v y) ∘ finCongr (hw (u y)).symm
  let f (y : Y) := (degreeLTEquiv (K (u y)) (n y)).symm (c y)
  have hh := ((hd.add ht).add ht).pull b
  have hc : Vector B (fun y => r (u y)) c := by
    apply Vector.tab hh
    intro Z C w j g hj
    exact (hv.pull g).get (fun z => finCongr (hw (u (w z))).symm (j z)) hj
  have hf : Vector B (fun y => r (u y)) (fun y => coefs (n y) (f y).val) := by
    apply hc.cong
    intro y; exact ((degreeLTEquiv (K (u y)) (n y)).apply_symm_apply (c y)).symm
  have hl (y : Y) : (f y).val.natDegree < n y :=
    degree_small (by unfold n m; have := hpos (u y); omega) _
  exact can_trim (k.pull b) ((hd.add ht).pull b) (ht.pull b) (ha.pull b)
    (f:=fun y => (f y).val) hf hl

end
end HardRank
#print axioms HardRank.can_observe
