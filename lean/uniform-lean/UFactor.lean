import USeparate

/- One rank-one update per coordinate, in order. A coordinate already
   at its target gives a zero displacement. No pivot search over vectors. -/
namespace HardRank.Factor
open Shortening
noncomputable section
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (e : M ≃ₗ[K] (Fin n → K)) (A T : M →ₗ[K] M)

def agreement : M →ₗ[K] M := T.comp (toKer e e (T-A))

theorem agreement_mem (x : M) :
    x ∈ LinearMap.range (agreement e A T) ↔ ∃ w, T w = A w ∧ T w = x := by
  simp only [agreement,image_ker,LinearMap.sub_apply,sub_eq_zero]

theorem shared (z : M) :
    z ∈ LinearMap.range (agreement e A T) ↔ z ∈ (LinearMap.ker (T-A)).map T := by
  simp only [agreement_mem,Submodule.mem_map,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]

def improve (x : M) : Update K M :=
  ⟨adapted e (agreement e A T) (T x) (A x), A x - T x⟩

theorem keep (x z : M) (hz : T z = A z) : (improve e A T x).act (T z) = A z := by
  have hf := adapted_zero e (agreement e A T) (T x) (A x) (T z)
    ((agreement_mem _ _ _ _).mpr ⟨z,hz,rfl⟩)
  rw [Update.act_apply]
  simp only [improve,hf,zero_smul,add_zero]
  exact hz

variable {A T}
theorem new (hk : LinearMap.ker T ≤ LinearMap.ker A) (x : M) :
    (improve e A T x).act (T x) = A x ∧
    LinearMap.ker ((improve e A T x).act.comp T) ≤ LinearMap.ker A := by
  by_cases hx : T x = A x
  · have he : (improve e A T x).act = LinearMap.id := by ext; simp [improve,hx]
    rw [he,LinearMap.id_comp]
    exact ⟨hx,hk⟩
  have hn : T x ∉ LinearMap.range (agreement e A T) :=
    fun h => Update.fresh hk hx ((shared e A T _).mp h)
  exact Update.pivot hk (adapted_one e _ _ (A x) hn)
    (fun h => (shared e A T _).mp (adapted_mem _ _ _ _ h))

variable (A)

def unit (j : ℕ) : M := e.symm (fun i => if i.val = j then 1 else 0)

def state : ℕ → M →ₗ[K] M
  | 0 => LinearMap.id
  | j+1 =>
    let T := state j
    (improve e A T (unit e j)).act.comp T

def steps (j : ℕ) := improve e A (state e A j) (unit e j)

theorem invariant (i : ℕ) :
    LinearMap.ker (state e A i) ≤ LinearMap.ker A ∧
    ∀ j < i, state e A i (unit e j) = A (unit e j) := by
  induction i with
  | zero => exact ⟨by simp [state],fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ i ih =>
    have ht := new e ih.1 (unit e i)
    refine ⟨ht.2,?_⟩
    intro j hj
    by_cases he : j = i
    · subst j; exact ht.1
    exact keep e A (state e A i) (unit e i) (unit e j) (ih.2 j (by omega))

theorem state_eq (i : ℕ) : Update.run (steps e A) LinearMap.id i = state e A i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Update.next,ih]; rfl

theorem last : Update.run (steps e A) LinearMap.id n = A := by
  rw [state_eq]
  have he : coeff e e (state e A n) = coeff e e A := by
    ext i j
    have hu : e.symm (Pi.single j 1) = unit e j.val := by
      unfold unit
      congr 1
      funext k
      simp [Pi.single_apply,Fin.ext_iff]
    rw [coeff,coeff,Matrix.of_apply,Matrix.of_apply,hu,(invariant e A n).2 _ j.isLt]
  apply LinearMap.ext
  intro x
  apply e.injective
  rw [← coeff_eval e e _ x,he,coeff_eval]

end
end HardRank.Factor
#print axioms HardRank.Factor.last
