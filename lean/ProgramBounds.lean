import BaseBounds
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

theorem under {i : ℕ} (hb : 100 ≤ b) (hp : b^160 < p) (hi : i ≤ 160) : b^i < p :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hi) hp

theorem smaller (hb : 100 ≤ b) (hp : b^160 < p) : b < p := by
  simpa only [pow_one] using under hb hp (show 1 ≤ 160 by decide)

theorem slots_bound {n m N : ℕ} (hp : 100 ≤ p) (hn : n ≤ p) (hm : m ≤ p) (hN : N ≤ 12*p) :
    2+(CrossField.slots (2*p+1) m N n + N) ≤ p^4 := by
  have h2 : 100*p ≤ p^2 := by rw [sq]; gcongr
  have h3 : 100*p^2 ≤ p^3 := by rw [pow_succ p 2,mul_comm 100]; gcongr
  have h4 : 100*p^3 ≤ p^4 := by rw [pow_succ p 3,mul_comm 100]; gcongr
  unfold CrossField.slots
  calc
    _ ≤ 2+(p+((2*p+1)*p+(12*p)*4)*(p+1)+12*p) := by gcongr
    _ ≤ _ := by nlinarith only [hp,h2,h3,h4]

theorem program_size (hb : 100 ≤ b) (ha : a ≤ b) (hh : h = depth a b) (hp : b^160 < p) :
    initial b h p ≤ limit p ∧
    2+checksPerSite b h p ≤ p^4 ∧ gross b h p ≤ p^(3*b+5) := by
  have hbp := smaller hb hp
  obtain ⟨_,_,hn,hm⟩ := lengths hb ha hh
  have hn' := (hn.trans_lt (under hb hp (by decide))).le
  have hm' := (hm.trans_lt (under hb hp (by decide))).le
  have hN : tests b h p ≤ 12*p := by unfold tests; omega
  have hk : 2+checksPerSite b h p ≤ p^4 := slots_bound (by omega) hn' hm' hN
  have hi : initial b h p ≤ limit p := by
    unfold checksPerSite at hk
    unfold limit
    omega
  refine ⟨hi,hk,?_⟩
  have ht := ((bases hb ha).2.2.2.2.trans_lt (under hb hp (by decide))).le
  unfold gross
  calc
    _ ≤ p * p^4 * p^(3*b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ht hk)
    _ = _ := by rw [pow_add]; ring

theorem error_terms (hb : 100 ≤ b) (hp : b^160 < p) {N : ℕ} (hN : 2+N ≤ p^4) :
    (N+1:ℝ)*tolerance p ≤ 1/2 ∧
    (scale b:ℝ)^20*(rate b + (2*N+1:ℝ)*tolerance p) ≤ 1 := by
  have hbp := smaller hb hp
  have h1 : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have h4 : (scale b:ℝ)^20 ≤ (b:ℝ)^60 := by
    have hs : (scale b:ℝ) ≤ (b:ℝ)^3 := by exact_mod_cast scale_bound hb
    rw [show 60 = 3*20 by decide,pow_mul]
    gcongr
  have h5 : (N:ℝ)+1 ≤ (p:ℝ)^4 := by exact_mod_cast (show N+1 ≤ p^4 by omega)
  have hh : (2*N+1:ℝ)*tolerance p ≤ 1/(b:ℝ)^70 := by
    unfold tolerance
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hb' : (b:ℝ)^70 ≤ p := by exact_mod_cast (under hb hp (show 70 ≤ 160 by decide)).le
    calc
      _ ≤ (p:ℝ)^4 * p * p := by
        have hh : (2*N+1:ℝ) ≤ (p:ℝ)^4*p := by nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) 4]
        gcongr
      _ = (p:ℝ)^6 := by ring
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
  constructor
  · unfold tolerance
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    calc
      _ ≤ (p:ℝ)^4*p := by gcongr
      _ = (p:ℝ)^5 := by ring
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
  unfold rate
  calc
    _ ≤ (b:ℝ)^60 * (1/(b:ℝ)^70+1/(b:ℝ)^70) := by unfold tolerance at *; gcongr
    _ = ((b:ℝ)^60 * 2) / (b:ℝ)^70 := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),one_mul]
      calc
        _ ≤ (b:ℝ)^60 * b := by gcongr
        _ = (b:ℝ)^61 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

end Outer.Parameters
#print axioms Outer.Parameters.program_size
#print axioms Outer.Parameters.error_terms
