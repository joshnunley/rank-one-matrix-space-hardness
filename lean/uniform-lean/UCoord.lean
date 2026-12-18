import UOrder

/- Coordinate matrices, computed by applying a linear map to single units.
   These let a round materialize a linear map once and discard its construction. -/
noncomputable section
namespace HardRank
open Matrix Module

def coeff {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {n m : ℕ} (e : V ≃ₗ[K] (Fin n → K)) (f : W ≃ₗ[K] (Fin m → K))
    (L : V →ₗ[K] W) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => f (L (e.symm (Pi.single j 1))) i

theorem coeff_eval {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {n m : ℕ}
    (e : V ≃ₗ[K] (Fin n → K)) (f : W ≃ₗ[K] (Fin m → K)) (L : V →ₗ[K] W) (v : V) :
    coeff e f L *ᵥ e v = f (L v) := by
  have hv : ∑ j, (e v) j • e.symm (Pi.single j 1) = v := by
    apply e.injective
    rw [map_sum]
    simp only [map_smul,LinearEquiv.apply_symm_apply]
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (L (∑ j, (e v) j • e.symm (Pi.single j 1))) := by
      rw [map_sum,map_sum]
      funext i
      simp only [mulVec,dotProduct,coeff,of_apply,Finset.sum_apply,map_smul,
        Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [hv]

variable {X : Type} {A : View X} {K : X → Type} [∀ x, Field (K x)]
    {r : (x : X) → Numbering (K x)} {m n : X → ℕ}

theorem FieldOps.mulVec (h : FieldOps A r) (hm : NatCan A m) (hn : NatCan A n)
    {M : (x : X) → Matrix (Fin (m x)) (Fin (n x)) (K x)}
    {v : (x : X) → Fin (n x) → K x} (hM : Mat A r M) (hv : Vector A r v) :
    Vector A r (fun x => M x *ᵥ v x) := by
  apply Vector.tab hm
  intro Y B u i a hi
  apply (h.pull a).sum (hn.pull a) (fun y j => M (u y) (i y) j * v (u y) j)
  intro Z C w j b hj
  have p := a.trans b
  exact (h.pull p).mul ((hM.pull p).get (fun z => i (w z)) j (hi.pull b) hj)
    ((hv.pull p).get j hj)

theorem FieldOps.single (h : FieldOps A r) (hn : NatCan A n)
    (j : (x : X) → Fin (n x)) (hj : NatCan A fun x => (j x).val) :
    Vector A r (fun x => Pi.single (j x) 1) := by
  apply Vector.tab hn
  intro Y B u i a hi
  apply ((Test.finEq i (fun y => j (u y)) hi (hj.pull a)).iteElem
    (h.one.pull a) (h.zero.pull a)).cong
  intro y; simp [Pi.single_apply]

variable {M N : X → Type} [∀ x, AddCommGroup (M x)] [∀ x, Module (K x) (M x)]
    [∀ x, AddCommGroup (N x)] [∀ x, Module (K x) (N x)]
    {e : (x : X) → M x ≃ₗ[K x] (Fin (n x) → K x)}
    {f : (x : X) → N x ≃ₗ[K x] (Fin (m x) → K x)}
    {L : (x : X) → M x →ₗ[K x] N x}

theorem FieldOps.coeff (h : FieldOps A r) (hn : NatCan A n) (hm : NatCan A m)
    (he : ∀ {Y : Type} {B : View Y} {u : Y → X} (v : (y : Y) → M (u y)),
      Access A B u → Vector B (fun y => r (u y)) (fun y => e (u y) (v y)) →
        Vector B (fun y => r (u y)) (fun y => f (u y) (L (u y) (v y)))) :
    Mat A r (fun x => HardRank.coeff (e x) (f x) (L x)) := by
  apply Mat.tab hm hn
  intro Y B u i j a hi hj
  let v (y : Y) := (e (u y)).symm (Pi.single (j y) 1)
  have hv : Vector B (fun y => r (u y)) (fun y => e (u y) (v y)) := by
    simpa only [v,LinearEquiv.apply_symm_apply] using (h.pull a).single (hn.pull a) j hj
  exact (he v a hv).get i hi

theorem FieldOps.applyCoeff (h : FieldOps A r) (hn : NatCan A n) (hm : NatCan A m)
    (hL : Mat A r (fun x => HardRank.coeff (e x) (f x) (L x))) {v : (x : X) → M x}
    (hv : Vector A r (fun x => e x (v x))) :
    Vector A r (fun x => f x (L x (v x))) := by
  simpa only [coeff_eval] using h.mulVec hm hn hL hv

end HardRank
#print axioms HardRank.FieldOps.coeff
#print axioms HardRank.FieldOps.applyCoeff
