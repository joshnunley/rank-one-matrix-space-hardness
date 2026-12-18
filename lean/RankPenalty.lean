import Linearized
open Polynomial Finset Module DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Penalty
variable {E F : Type} [Field E] [Field F] {n m r : ℕ}

abbrev Pair (F : Type) (n : ℕ) := Square F n × Square F n

/-- A rank-metric code of dimension 2 n² on side 2 n. -/
theorem from_extension (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [FiniteDimensional F E] (he : finrank F E = 2*n) :
    ∃ P : Pair F n →ₗ[F] Square F (2*n), ∀ v, v ≠ 0 → n ≤ (P v).rank := by
  have hc : finrank F (Pair F n) = finrank F (Fin n → E) := by
    rw [finrank_prod,finrank_matrix,finrank_pi_fintype,he]
    simp
    ring
  let K := LinearEquiv.ofFinrankEq (Pair F n) (Fin n → E) hc
  let b := (finBasis F E).reindex (finCongr he)
  refine ⟨(LinearMap.toMatrix b b).toLinearMap.comp ((encode F).comp K.toLinearMap),?_⟩
  intro v hv
  change n ≤ (LinearMap.toMatrix b b (encode F (K v))).rank
  rw [Matrix.rank_eq_finrank_range_toLin _ b b,Matrix.toLin_toMatrix]
  have h1 : K v ≠ 0 := fun h => hv (K.injective (h.trans K.map_zero.symm))
  have h2 := small_kernel F _ h1
  have h3 := (encode F (K v)).finrank_range_add_finrank_ker
  omega

theorem rank_code (F : Type) [Field F] [Finite F] (hn : 0 < n) :
    ∃ P : Pair F n →ₗ[F] Square F (2*n), ∀ v, v ≠ 0 → n ≤ (P v).rank := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let E := FiniteField.Extension F p (2*n)
  let _ : Fintype E := Fintype.ofFinite E
  exact from_extension F E (FiniteField.finrank_extension F p (2*n))

end Outer.Penalty
#print axioms Outer.Penalty.from_extension
#print axioms Outer.Penalty.rank_code
