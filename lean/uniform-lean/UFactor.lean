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
  · have he (v : M) : (improve e A T x).act v = v := by simp [improve,hx]
    refine ⟨(he _).trans hx,?_⟩
    intro z hz
    rw [LinearMap.mem_ker,LinearMap.comp_apply,he] at hz
    exact hk hz
  have hn : T x ∉ LinearMap.range (agreement e A T) := by
    intro h
    obtain ⟨w,hw,hT⟩ := (agreement_mem _ _ _ _).mp h
    have ha : A (w-x) = 0 := hk (LinearMap.mem_ker.mpr (by rw [map_sub,hT,sub_self]))
    rw [map_sub,sub_eq_zero] at ha
    exact hx (hT.symm.trans (hw.trans ha))
  let f := adapted e (agreement e A T) (T x) (A x)
  have he : f (T x) = 1 := adapted_one _ _ _ _ hn
  constructor
  · change T x + f (T x) • (A x - T x) = A x
    rw [he,one_smul]; abel
  intro z hz
  change T z + f (T z) • (A x - T x) = 0 at hz
  have ht : T z = f (T z) • (T x - A x) := by
    rw [← neg_sub,smul_neg]
    exact eq_neg_of_add_eq_zero_left hz
  have ha := congrArg f ht
  rw [map_smul,map_sub,he,smul_eq_mul] at ha
  have hp : f (T z) * f (A x) = 0 := by linear_combination ha
  rcases mul_eq_zero.mp hp with h|h
  · exact hk (LinearMap.mem_ker.mpr (by rw [ht,h,zero_smul]))
  obtain ⟨w,hw,hw'⟩ := (agreement_mem _ _ _ _).mp (adapted_mem e (agreement e A T) (T x) (A x) h)
  have hy : T (z - f (T z) • (x-w)) = 0 := by
    rw [map_sub,map_smul,map_sub,hw',← ht,sub_self]
  have hr : A (z - f (T z) • (x-w)) = 0 := hk (LinearMap.mem_ker.mpr hy)
  rw [map_sub,map_smul,map_sub,← hw,hw',sub_self,smul_zero,sub_zero] at hr
  exact hr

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
