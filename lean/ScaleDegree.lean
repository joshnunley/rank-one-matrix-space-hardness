import ScaleSearch
import PolynomialGap
open DistanceRank
namespace Outer.Parameters.Scale
variable {a b p q u n : ℕ} {ε : ℝ} (H : Scale a b p q u)
include H

theorem degree_cost (hn : n ≤ p^((a+14)*b)) (k : ℕ) (hk : 1 < k) :
    2 * Nat.clog k (n*n+1) ≤ p := by
  obtain ⟨hb,ha⟩ := H.large.b_sizes H.base_eq
  have ht : Nat.clog 2 n ≤ b*161*((a+14)*b) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_mul,pow_mul 2 b 161]
    exact hn.trans (Nat.pow_le_pow_left (H.p_hi.trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) _)
  have hv := degree_upper n k hk
  have hw : b*161*((a+14)*b) ≤ 322*b^3 := by
    calc
      _ ≤ b*161*((2*b)*b) := by gcongr; omega
      _ = _ := by ring
  have hs : 10000*b^3 ≤ b^5 := by
    rw [show (5:ℕ) = 2+3 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (show 10000 ≤ b^2 by nlinarith)
  have hf : b^5 ≤ p := (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 160)).trans H.p_lo.le
  have hh : 1 ≤ b^3 := Nat.one_le_pow _ _ (by omega)
  omega

theorem loss_absorbed (he : 0 < ε) (hx : 40 ≤ (a:ℝ)*ε)
    (hn : p^(3*b) ≤ n) (hn' : n ≤ p^((a+14)*b)) (k : ℕ) (hk : 1 < k) :
    2*(Nat.clog k (n*n+1):ℝ) ≤ (n:ℝ)^(ε/2) := by
  have hd := H.degree_cost hn' k hk
  obtain ⟨_,ha⟩ := H.large.b_sizes H.base_eq
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast H.first.one_lt.le
  have h2 : (a:ℝ) ≤ b := by exact_mod_cast ha
  have h3 : (↑(p^(3*b):ℕ):ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (p:ℝ) := by exact_mod_cast hd
    _ = (p:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
    _ ≤ (p:ℝ)^((↑(3*b:ℕ):ℝ)*(ε/2)) := by
      apply Real.rpow_le_rpow_of_exponent_le h1
      push_cast
      linarith only [hx,mul_le_mul_of_nonneg_right h2 he.le]
    _ = ((p^(3*b):ℕ):ℝ)^(ε/2) := by
      rw [Real.rpow_natCast_mul (by positivity),Nat.cast_pow]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by positivity)

end Outer.Parameters.Scale
#print axioms Outer.Parameters.Scale.degree_cost
#print axioms Outer.Parameters.Scale.loss_absorbed
