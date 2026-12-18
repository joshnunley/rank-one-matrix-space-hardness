import RankPenalty
open Polynomial Finset Module DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Penalty
variable {E F : Type} [Field E] [Field F] {n m r : ℕ}

open Matrix

def order (n : ℕ) : Fin (3*n) ≃ (Fin n ⊕ Fin (2*n)) :=
  Fintype.equivOfCardEq (by simp; omega)

def block (M : Square F n) (B : Square F (2*n)) : Square F (3*n) :=
  (fromBlocks M 0 0 B).submatrix (order n) (order n)

def row (n : ℕ) : Fin n ↪ Fin (3*n) where
  toFun i := (order n).symm (.inl i)
  inj' := (order n).symm.injective.comp Sum.inl_injective

theorem top (M : Square F n) (B : Square F (2*n)) (i j : Fin n) :
    block M B (row n i) (row n j) = M i j := by simp [block,row]

theorem lower (M : Square F n) (B : Square F (2*n)) :
    B.rank ≤ (block M B).rank := by
  rw [block,Matrix.rank_submatrix]
  exact Routing.rank_part (fromBlocks M 0 0 B) Sum.inr Sum.inr

theorem same (M : Square F n) : (block M 0).rank = M.rank := by
  rw [block,Matrix.rank_submatrix]
  let P : Matrix (Fin n ⊕ Fin (2*n)) (Fin n) F :=
    Matrix.of fun r i => if r = .inl i then 1 else 0
  have h : fromBlocks M 0 0 (0 : Square F (2*n)) = P * M * Pᵀ := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply,P]
  apply le_antisymm
  · rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact Routing.rank_part (fromBlocks M 0 0 (0 : Square F (2*n))) Sum.inl Sum.inl

def display (f : Square F n →ₗ[F] Square F (2*n)) : Square F n →ₗ[F] Square F (3*n) where
  toFun M := block M (f M)
  map_add' := by
    intro M N
    change block (M+N) (f (M+N)) = block M (f M) + block N (f N)
    rw [map_add,block,block,block]
    change _ = (fromBlocks M 0 0 (f M)+fromBlocks N 0 0 (f N)).submatrix (order n) (order n)
    rw [fromBlocks_add,zero_add,zero_add]
  map_smul' := by
    intro c M
    change block (c • M) (f (c • M)) = c • block M (f M)
    rw [map_smul,block,block]
    change _ = (c • fromBlocks M 0 0 (f M)).submatrix (order n) (order n)
    rw [fromBlocks_smul,smul_zero,smul_zero]

theorem systematic (f : Square F n →ₗ[F] Square F (2*n)) :
    Function.Injective (display f) := by
  intro M N h
  ext i j
  rw [← top M (f M),← top N (f N)]
  exact congrArg (fun Z => Z (row n i) (row n j)) h

end Outer.Penalty
#print axioms Outer.Penalty.same
#print axioms Outer.Penalty.lower
#print axioms Outer.Penalty.systematic
