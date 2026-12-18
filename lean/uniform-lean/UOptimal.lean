import UFactor

/- The coordinate algorithm pads its output with idle steps. Count only
nonzero displacements, allowing every field and every coordinate order. -/
namespace HardRank.Factor
open Shortening Module
open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (e : M ≃ₗ[K] (Fin n → K)) (A : M →ₗ[K] M)

/-- Every changed column adds an independent agreement. -/
theorem progress [FiniteDimensional K M] (k : ℕ) :
    finrank K (LinearMap.ker (LinearMap.id - A)) + Update.active (steps e A) k ≤
      finrank K (LinearMap.ker (state e A k - A)) := by
  induction k with
  | zero => simp [state,Update.active]; exact le_rfl
  | succ k ih =>
    have sub : LinearMap.ker (state e A k - A) ≤ LinearMap.ker (state e A (k+1) - A) := by
      intro z hz
      exact sub_eq_zero.mpr (keep e A _ _ z (sub_eq_zero.mp hz))
    rw [Update.active_succ,← Nat.add_assoc]
    split
    · rw [Nat.add_zero]
      exact ih.trans (Submodule.finrank_mono sub)
    · rename_i ne
      have h : ¬ LinearMap.ker (state e A (k+1) - A) ≤ LinearMap.ker (state e A k - A) := by
        intro le
        have hx := (invariant e A (k+1)).2 k (Nat.lt_succ_self k)
        have he : unit e k ∈ LinearMap.ker (state e A k - A) := le (sub_eq_zero.mpr hx)
        exact ne (sub_eq_zero.mpr (sub_eq_zero.mp he).symm)
      exact Nat.lt_of_le_of_lt ih (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge sub h))

/-- After discarding idle steps the uniform construction meets the
rank lower bound. The machine itself still uses the padded schedule. -/
theorem optimal :
    Update.active (steps e A) n = finrank K (LinearMap.range (LinearMap.id - A)) := by
  let : FiniteDimensional K M := Module.Finite.equiv e.symm
  have h := Update.necessary_active (steps e A) LinearMap.id n
  rw [last] at h
  have hu := (progress e A n).trans (LinearMap.ker (state e A n - A)).finrank_le
  have he := (LinearMap.id - A).finrank_range_add_finrank_ker
  omega

end HardRank.Factor
#print axioms HardRank.Factor.optimal
