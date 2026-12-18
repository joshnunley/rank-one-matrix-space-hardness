import SystematicBlock
open Polynomial Finset Module DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Penalty
variable {E F : Type} [Field E] [Field F] {n m r : ℕ}

open Matrix

def removed (F : Type) [Field F] (P : Fin n → Prop) : Square F n →ₗ[F] Square F n where
  toFun M := M * diagonal (fun i => if P i then 0 else 1)
  map_add' := by intro M N; exact Matrix.add_mul _ _ _
  map_smul' := by intro c M; exact Matrix.smul_mul _ _ _

theorem removed_iff (P : Fin n → Prop) (M : Square F n) :
    removed F P M = 0 ↔ ∀ j, ¬P j → ∀ i, M i j = 0 := by
  constructor
  · intro h j hj i
    have he := congrArg (fun Z => Z i j) h
    simpa [removed,Matrix.mul_diagonal,hj] using he
  intro h
  ext i j
  by_cases hj : P j
  · simp [removed,Matrix.mul_diagonal,hj]
  simp [removed,Matrix.mul_diagonal,hj,h j hj i]

theorem on_unit (P : Fin n → Prop) (i j : Fin n) :
    removed F P (single i j 1) = if P j then 0 else single i j 1 := by
  ext a b
  by_cases hb : j = b
  · subst b
    by_cases h : P j <;> simp [removed,Matrix.mul_diagonal,h]
  by_cases h : P j <;> simp [removed,Matrix.mul_diagonal,h,hb]

variable (B : Pair F n →ₗ[F] Square F (2*n)) (A : Square F n →ₗ[F] Square F n)
    (P : Fin n → Prop)

def penalty : Square F n →ₗ[F] Square F (2*n) :=
  B.comp (A.prod (removed F P))

theorem zero_check {L : Submodule F (Square F n)} (hA : ∀ M, A M = 0 ↔ M ∈ L)
    (X : Square F n) : (A X,removed F P X) = (0 : Pair F n) ↔ X ∈ columns L P := by
  change (A X,removed F P X) = (0,0) ↔ _
  rw [Prod.mk.injEq,hA,removed_iff]
  exact Iff.rfl

theorem penalized {L : Submodule F (Square F n)} (hA : ∀ M, A M = 0 ↔ M ∈ L)
    (hB : ∀ v, v ≠ 0 → n ≤ (B v).rank) (X : Square F n) :
    (X ∈ columns L P → (display (penalty B A P) X).rank = X.rank) ∧
    (X ∉ columns L P → n ≤ (display (penalty B A P) X).rank) := by
  change (_ → (block X (B (A X,removed F P X))).rank = X.rank) ∧
    (_ → n ≤ (block X (B (A X,removed F P X))).rank)
  rw [← zero_check A P hA X]
  exact ⟨fun h => by rw [h,map_zero,same],fun h => (hB _ h).trans (lower _ _)⟩

theorem basis_gap {L : Submodule F (Square F n)} (hA : ∀ M, A M = 0 ↔ M ∈ L)
    (hB : ∀ v, v ≠ 0 → n ≤ (B v).rank) {ε δ : ℝ} {S : Prop}
    (hs : Separates (columns L P) δ S)
    (hl : ((3*n:ℕ):ℝ)^(1-ε) ≤ (n:ℝ)^(1-δ)) (hn : ((3*n:ℕ):ℝ)^(1-ε) < n) :
    Separates (LinearMap.range (display (penalty B A P))) ε S := by
  constructor
  · intro h
    obtain ⟨X,hx,hr⟩ := hs.1 h
    exact ⟨_,LinearMap.mem_range.mpr ⟨X,rfl⟩,((penalized B A P hA hB X).1 hx).trans hr⟩
  intro h Z hz hne
  obtain ⟨X,rfl⟩ := LinearMap.mem_range.mp hz
  have hx : X ≠ 0 := fun he => hne (he.symm ▸ map_zero _)
  by_cases hp : X ∈ columns L P
  · rw [(penalized B A P hA hB X).1 hp]
    exact hl.trans_lt (hs.2 h X hp hx)
  exact hn.trans_le (Nat.cast_le.mpr ((penalized B A P hA hB X).2 hp))

end Outer.Penalty
#print axioms Outer.Penalty.on_unit
#print axioms Outer.Penalty.basis_gap
