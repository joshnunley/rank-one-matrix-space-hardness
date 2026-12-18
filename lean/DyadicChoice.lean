import AchievedGap
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

def base (u : ℕ) := (2^u)^2

theorem enough (ha : 1 ≤ a) : ∀ᶠ u : ℕ in atTop, Large a u (2^u) := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 4
    (show (1:ℝ) < 2 by norm_num)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_ge_atTop (20000*a)] with u hu hu'
  change ‖(u:ℝ)^4‖ ≤ 1*‖(2:ℝ)^u‖ at hu
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hu
  exact ⟨ha,hu',by exact_mod_cast hu,le_rfl⟩

theorem base_succ (u : ℕ) : base (u+1) = 4*base u := by
  unfold base
  rw [pow_succ 2 u]
  ring

theorem between (h : 4 ≤ b) : (4*b)^(4*b) ≤ (b^b)^8 := by
  have h1 : 4*b ≤ b^2 := by rw [sq]; gcongr
  calc
    _ ≤ (b^2)^(4*b) := Nat.pow_le_pow_left h1 _
    _ = (b^b)^8 := by rw [← pow_mul,← pow_mul]; congr 1; ring

theorem grows (u : ℕ) : u < base u :=
  Nat.lt_two_pow_self.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem pick (ha : 1 ≤ a) (M : ℕ) :
    ∃ K : ℕ, ∀ s : ℕ, ∃ u : ℕ, Large a u (2^u) ∧ M ≤ base u ∧
      s ≤ (base u)^(base u) ∧ (base u)^(base u) ≤ (K+s)^8 := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (enough ha)
  let l := t+M
  refine ⟨(base l)^(base l),?_⟩
  intro s
  have h : ∃ u, l ≤ u ∧ s ≤ (base u)^(base u) := by
    have h0 := grows (l+s)
    exact ⟨l+s,by omega,(show s ≤ base (l+s) by omega).trans (Nat.le_self_pow (by omega) _)⟩
  let k := Nat.find h
  obtain ⟨hk,hk'⟩ : l ≤ k ∧ s ≤ (base k)^(base k) := Nat.find_spec h
  have hm := grows k
  refine ⟨k,ht k (by unfold l at hk; omega),by unfold l at hk; omega,hk',?_⟩
  rcases hk.eq_or_lt with he|he
  · rw [← he]
    exact (Nat.le_add_right _ s).trans (Nat.le_self_pow (by decide) _)
  let j := k-1
  have hj : l ≤ j := by unfold j; omega
  have hsmall : (base j)^(base j) < s := Nat.lt_of_not_le fun hx =>
    Nat.find_min h (show j < k by unfold j; omega) ⟨hj,hx⟩
  have hj' : 4 ≤ base j := by
    have hh := ((ht j (by unfold l at hj; omega)).b_sizes rfl).1
    unfold base
    omega
  rw [show k = j+1 by unfold j; omega,base_succ]
  exact (between hj').trans (Nat.pow_le_pow_left (hsmall.le.trans (Nat.le_add_left _ _)) _)

theorem prime_choice {n k : ℕ} (hn : 2 ≤ n) :
    ∃ z : ℕ, z.Prime ∧ n^k < z ∧ z ≤ n^(k+1) := by
  obtain ⟨z,hz,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n^k) (by positivity)
  rw [pow_succ' n k]
  exact ⟨z,hz,h1,h2.trans (Nat.mul_le_mul_right _ hn)⟩

theorem output_bound {s K : ℕ} (hp : p ≤ b^161) (hs : b^b ≤ (K+s)^8) :
    p^((a+14)*b) ≤ (K+s)^(8*161*(a+14)) := by
  calc
    _ ≤ (b^161)^((a+14)*b) := Nat.pow_le_pow_left hp _
    _ = (b^b)^(161*(a+14)) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ ((K+s)^8)^(161*(a+14)) := Nat.pow_le_pow_left hs _
    _ = _ := by rw [← pow_mul,Nat.mul_assoc]

end Outer.Parameters
#print axioms Outer.Parameters.pick
#print axioms Outer.Parameters.prime_choice
#print axioms Outer.Parameters.output_bound
