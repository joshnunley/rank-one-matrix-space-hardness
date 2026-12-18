import RoundRoom
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

theorem factor_bound (hp : 100 ≤ p) :
    2*cost (lengthBound (limit p)) ≤ (p:ℝ)^6 := by
  have h : (100:ℝ) ≤ p := by exact_mod_cast hp
  have hs : (10000:ℝ) ≤ (p:ℝ)^2 := by nlinarith
  have hr : (1:ℝ) ≤ (p:ℝ)^4 := one_le_pow₀ (by linarith)
  unfold cost lengthBound limit
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (p:ℝ)^4 by positivity),hr]

theorem error_budget {r : ℕ} (H : Large a u c) (hp : 100 ≤ p) (hr : r ≤ u^2) :
    loss u p * (2*cost (lengthBound (limit p)))^r ≤ tolerance p := by
  have h : (100:ℝ) ≤ p := by exact_mod_cast hp
  have hf := factor_bound hp
  have hf' : 0 ≤ 2*cost (lengthBound (limit p)) := by unfold cost; positivity
  have hh := H.size_q
  unfold loss tolerance
  rw [one_div,inv_mul_eq_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ ((p:ℝ)^6)^r * (p:ℝ)^8 := by gcongr
    _ = (p:ℝ)^(6*r+8) := by rw [pow_add,pow_mul]
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)

theorem growth_bound (hp : 100 ≤ p) (hc : 100 ≤ c) (hq : q ≤ p^(c+1)) :
    growth q (limit p) ≤ p^(3*c) := by
  have h1 : 20 ≤ p^1 := by rw [pow_one]; omega
  have h2 : limit p + 1 ≤ p^5 := add_bound (by omega) le_rfl (Nat.one_le_pow 4 p (by omega))
  unfold growth
  rw [sq]
  refine (prod_bound (prod_bound h1 (prod_bound hq hq)) h2).trans ?_
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem total_cost {r : ℕ} (H : Large a u c) (hb : b = c^2)
    (hp : b^160 < p) (hq : q ≤ p^(c+1)) (hr : r ≤ u^2) :
    growth q (limit p)^r * gross b (depth a b) p ≤ p^(5*b) := by
  obtain ⟨hb',ha⟩ := H.b_sizes hb
  have hbp := smaller hb' hp
  have h0 := growth_bound (by omega) H.size_q.1 hq
  have ht := (program_size hb' ha rfl hp).2.2
  calc
    _ ≤ (p^(3*c))^r * p^(3*b+5) := Nat.mul_le_mul (Nat.pow_le_pow_left h0 _) ht
    _ = p^(3*c*r+(3*b+5)) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by omega)
      have hr' : 3*r ≤ c := by have := H.size_q; omega
      have hh := Nat.mul_le_mul_left c hr'
      nlinarith only [hh,hb,hb']

theorem entries_bound {r m S : ℕ} (H : Large a u c) (hb : b = c^2)
    (hp : b^160 < p) (hq : q ≤ p^(c+1)) (hr : r ≤ u^2) (hm : m ≤ (a+8)*c)
    (hS : S ≤ growth q (limit p)^r * gross b (depth a b) p) :
    S * q^m ≤ p^((a+14)*b) := by
  have hs := hS.trans (total_cost H hb hp hq hr)
  have hbp := smaller (H.b_sizes hb).1 hp
  have h1 := H.size_q
  calc
    _ ≤ p^(5*b) * (p^(c+1))^m := Nat.mul_le_mul hs (Nat.pow_le_pow_left hq _)
    _ = p^(5*b+(c+1)*m) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by omega)
      have hh : a+8 ≤ c := by omega
      rw [hb]
      nlinarith only [Nat.mul_le_mul_left c hh,Nat.mul_le_mul_left (c+1) hm]

end Outer.Parameters
#print axioms Outer.Parameters.error_budget
#print axioms Outer.Parameters.total_cost
#print axioms Outer.Parameters.entries_bound
