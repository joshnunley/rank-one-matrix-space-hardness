import PolarTrim
open Polynomial Finset
noncomputable section
namespace Jet
variable {K I : Type*} [Field K] [Fintype I]

/-- The §4.3 polynomial for a linear combination of point evaluations.
The parameter n is one less than the ambient dimension. -/
def dual (n : ℕ) (v w : I → K) : K[X] :=
  ∑ i, C (w i) * (C (v i) - X)^n

theorem lower_dual (n : ℕ) (a : K) (v w : I → K) :
    lower (n+1) a (dual (n+1) v w) =
      dual n v (fun i => -(↑(n+1:ℕ):K) * (v i - a) * w i) := by
  unfold lower dual
  rw [map_sum,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [derivative_C_mul,derivative_pow_succ,map_sub derivative,derivative_C,derivative_X,
    pow_succ,map_mul,map_mul,map_neg,map_sub,Nat.cast_succ]
  ring

def scale (K : Type*) [Field K] (n : ℕ) : ℕ → K
  | 0 => 1
  | t+1 => scale K n t * -(↑(n+t+1:ℕ):K)

theorem trim_dual (n t : ℕ) (a : K) (v w : I → K) :
    trim (n+1) t a (dual (n+t) v w) =
      dual n v (fun i => scale K n t * (v i - a)^t * w i) := by
  induction t generalizing w with
  | zero => simp [trim,scale]
  | succ t ih =>
    rw [trim,show n+1+t=n+t+1 by omega,show n+(t+1)=n+t+1 by omega,lower_dual,ih]
    congr 1
    funext i
    rw [scale,pow_succ]
    ring

theorem scale_ne {p : ℕ} [CharP K p] {n t : ℕ} (h : n+t < p) : scale K n t ≠ 0 := by
  induction t with
  | zero => exact one_ne_zero
  | succ t ih =>
    rw [scale]
    refine mul_ne_zero (ih (by omega)) (neg_ne_zero.mpr ?_)
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

#print axioms trim_dual
#print axioms scale_ne
end Jet
