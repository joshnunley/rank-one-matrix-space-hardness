import GapSlack
open Finset Matrix AxisFit DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Routing
variable {T F I : Type} [Field T] [Field F] {l n m : ℕ}

variable {a s p K d : ℕ}
def side (n s p : ℕ) := n*(s^3*(p*2)+1)

theorem padding (ha : 1 ≤ a) (hp : 2 ≤ p) (hs : s^a ≤ n) (hp' : p^a ≤ n) :
    s ≤ side n s p ∧ side n s p ≤ n^7 ∧ (side n s p)^a ≤ n^(a+6) := by
  let z := max p s
  have hz : z^a ≤ n := by
    unfold z
    rcases le_total p s with h|h
    · rw [max_eq_right h]; exact hs
    rw [max_eq_left h]; exact hp'
  have h2 : 2 ≤ z := hp.trans (le_max_left _ _)
  have h3 := le_max_right p s
  have h4 := le_max_left p s
  have h5 : z ≤ n := (Nat.le_self_pow (by omega) _).trans hz
  have hc : s^3*(p*2)+1 ≤ z^6 := by
    apply Parameters.add_bound h2 _ (Nat.one_le_pow 5 z (by omega))
    calc
      _ ≤ z^3 * (z*z) := by unfold z at *; gcongr
      _ = _ := by ring
  have hle : side n s p ≤ n*z^6 := Nat.mul_le_mul_left _ hc
  refine ⟨(h3.trans h5).trans (Nat.le_mul_of_pos_right _ (by omega)),?_,?_⟩
  · rw [pow_succ' n 6]
    exact hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _))
  calc
    _ ≤ (n*z^6)^a := Nat.pow_le_pow_left hle _
    _ = n^a*(z^a)^6 := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 6]
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)

theorem polynomial (ha : 1 ≤ a) (hn : n ≤ (K+s^a)^d) (hm : m ≤ n^7) :
    m ≤ (K+2+s)^((a+1)*d*7) := by
  have h1 : K ≤ (K+2+s)^a := (show K ≤ K+2+s by omega).trans (Nat.le_self_pow (by omega) _)
  have h2 := Parameters.add_bound (by omega : 2 ≤ K+2+s) h1
    (Nat.pow_le_pow_left (by omega : s ≤ K+2+s) a)
  rw [pow_mul,pow_mul]
  exact hm.trans (Nat.pow_le_pow_left (hn.trans (Nat.pow_le_pow_left h2 _)) _)

theorem preserve {ε : ℝ} (hu : ε < 1) (ha : 1 ≤ a) (hx : 40 ≤ (a:ℝ)*(ε/2))
    (hn : 1 ≤ n) (hm : m^a ≤ n^(a+6)) :
    (m:ℝ)^(1-ε) ≤ (n:ℝ)^(1-ε/2) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < ε := by
    by_contra! hz
    linarith only [hx,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) a)
      (show ε/2 ≤ 0 by linarith)]
  have h3 : (m:ℝ)^a ≤ (n:ℝ)^(a+6) := by exact_mod_cast hm
  apply le_of_pow_le_pow_left₀ (n:=a) (by omega) (by positivity)
  calc
    _ = ((m:ℝ)^a)^(1-ε) := by
      rw [← Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]
    _ ≤ ((n:ℝ)^(a+6))^(1-ε) := Real.rpow_le_rpow (by positivity) h3 (by linarith)
    _ ≤ _ := by
      rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul_natCast (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le h1
      push_cast
      linarith

end Outer.Routing
#print axioms Outer.Routing.padding
#print axioms Outer.Routing.polynomial
#print axioms Outer.Routing.preserve
