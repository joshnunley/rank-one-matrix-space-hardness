import DistanceRank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Filter Real
namespace DistanceRank

/-!
The loss of twice the extension degree costs arbitrarily little in the
exponent. The theorems in this file are about promises, not running times.
-/

theorem degree_upper (n q : ℕ) (hq : 1 < q) :
    Nat.clog q (n*n+1) ≤ 2*Nat.clog 2 n+1 := by
  refine le_trans (Nat.clog_anti_left (by decide : 1 < 2) hq) ?_
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  have hn := Nat.le_pow_clog (by decide : 1 < 2) n
  rw [pow_succ, Nat.mul_comm 2 (Nat.clog 2 n), pow_mul]
  have h := Nat.mul_le_mul hn hn
  have hp : 0 < 2 ^ Nat.clog 2 n := pow_pos (by decide) _
  nlinarith

theorem absorb_log {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 < q →
      2 * (Nat.clog q (n*n+1) : ℝ) ≤ (n : ℝ) ^ δ := by
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hslow := (isLittleO_log_rpow_atTop hd).def
    (show 0 < Real.log 2 / 8 by positivity)
  have hfast := (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 12)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually hslow, hnat.eventually hfast,
      hnat.eventually (eventually_ge_atTop 1)] with n hn hn' hn1
  intro q hq
  have hp := Real.log_nonneg hn1
  have hx := Real.rpow_nonneg (show 0 ≤ (n : ℝ) by linarith) δ
  change ‖Real.log (n : ℝ)‖ ≤ Real.log 2 / 8 * ‖(n : ℝ)^δ‖ at hn
  rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs, abs_of_nonneg hx] at hn
  change 12 ≤ (n : ℝ)^δ at hn'
  have hb : Real.log (n : ℝ) / Real.log 2 ≤ (n : ℝ)^δ / 8 :=
    (div_le_iff₀ hlog).2 (by linarith)
  have hc : (Nat.clog 2 n : ℝ) < Real.log n / Real.log 2 + 1 := by
    rw [← Real.natCeil_logb_natCast, Nat.cast_ofNat, Real.logb]
    exact Nat.ceil_lt_add_one (div_nonneg hp hlog.le)
  have he : (Nat.clog q (n*n+1) : ℝ) ≤ 2*(Nat.clog 2 n : ℝ)+1 := by
    exact_mod_cast degree_upper n q hq
  linarith

/-- Over each fixed finite field, for all large n and every code and
positive threshold, both branches of the gap transfer simultaneously. -/
theorem asymptotic_transfer (F : Type*) [Field F] [Finite F]
    {ε : ℝ} (he : 0 < ε) (_hu : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (code : Submodule F (Word F n)) (T : ℕ), 0 < T →
      ∃ L : Submodule F (Square F n),
        Transfers code T (Nat.clog (Nat.card F) (n*n+1)) L ∧
        ((∃ v ∈ code, v ≠ 0 ∧ wt v ≤ T) → ∃ M ∈ L, M.rank = 1) ∧
        ((∀ v ∈ code, v ≠ 0 → (T : ℝ) * (n : ℝ)^(1-ε/2) < (wt v : ℝ)) →
          ∀ M ∈ L, M ≠ 0 → (n : ℝ)^(1-ε) < (M.rank : ℝ)) := by
  filter_upwards [absorb_log (show 0 < ε/2 by linarith), eventually_gt_atTop 0]
    with n hsize hn
  intro code T hT
  obtain ⟨L,hL⟩ := finite_transfer code hn hT
  refine ⟨L, hL, (transfer_gap (k := 0) hL).1, ?_⟩
  intro hdist M hm hne
  obtain ⟨v,hv,hv0,hw⟩ := hL.2 M hm hne
  specialize hsize (Nat.card F) Finite.one_lt_card
  by_contra! hr
  apply (not_le_of_gt (hdist v hv hv0))
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    (wt v : ℝ) ≤ 2 * (Nat.clog (Nat.card F) (n*n+1) : ℝ) * T * M.rank := by
      exact_mod_cast hw
    _ ≤ (n : ℝ)^(ε/2) * T * (n : ℝ)^(1-ε) := by gcongr
    _ = (T : ℝ) * (n : ℝ)^(1-ε/2) := by
      rw [show 1-ε/2 = ε/2 + (1-ε) by ring, Real.rpow_add hx]
      ring

end DistanceRank
#print axioms DistanceRank.asymptotic_transfer
