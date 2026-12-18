import Reconstruction
open Finset
open scoped Classical BigOperators
noncomputable section
namespace AxisFit
variable {T X W : Type*} [Fintype T] [Nonempty T] [Fintype X] [Nonempty X]

def miss (x y : W) : ℝ := if x = y then 0 else 1
def err (f g : T → W) := 𝔼 t, miss (f t) (g t)
def variance (z : ℝ) := z * (1-z)

theorem miss_nn (x y : W) : 0 ≤ miss x y := by unfold miss; split <;> norm_num

omit [Nonempty T] in
theorem err_nn (f g : T → W) : 0 ≤ err f g := expect_nonneg fun _ _ => miss_nn _ _

theorem err_le (f g : T → W) : err f g ≤ 1 := by
  apply expect_le univ_nonempty
  intro t _
  unfold miss
  split <;> norm_num

theorem miss_triangle (x y z : W) : miss x z ≤ miss x y + miss y z := by
  unfold miss
  split_ifs <;> simp_all

omit [Nonempty T] in
theorem err_triangle (f g h : T → W) : err f h ≤ err f g + err g h := by
  unfold err
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => miss_triangle _ _ _

omit [Nonempty T] in
theorem err_comm (f g : T → W) : err f g = err g f := by
  unfold err miss
  simp_rw [@eq_comm W (f _) (g _)]

omit [Nonempty T] [Nonempty X] in
theorem err_product (f g : T × X → W) :
    err f g = 𝔼 t, err (fun x => f (t,x)) (fun x => g (t,x)) := by
  unfold err
  rw [← univ_product_univ,expect_product]

/-- A path with one intermediate point bounds the probability of
starting in the error set and finishing outside it. -/
theorem variance_step (w : T → X → ℝ) (hw : ∀ t x, w t x = 0 ∨ w t x = 1) :
    variance (𝔼 t, 𝔼 x, w t x) ≤ (𝔼 t, variance (𝔼 x, w t x)) +
      𝔼 x, variance (𝔼 t, w t x) := by
  have h (t : T) (x y : X) (s : T) :
      w t x * (1-w s y) ≤ w t x * (1-w t y) + w t y * (1-w s y) := by
    rcases hw t x with a | a <;> rcases hw t y with b | b <;>
      rcases hw s y with c | c <;> rw [a,b,c] <;> norm_num
  have ht := expect_le_expect (s:=univ) fun t _ =>
    expect_le_expect (s:=univ) fun x _ =>
      expect_le_expect (s:=univ) fun y _ =>
        expect_le_expect (s:=univ) fun s _ => h t x y s
  simp only [expect_add_distrib,← mul_expect,← expect_mul,expect_sub_distrib,
    Fintype.expect_const] at ht
  rw [expect_comm (f:=fun y s => w s y),expect_comm (f:=fun t y => w t y * (1-𝔼 s, w s y))] at ht
  simp_rw [← expect_mul] at ht
  exact ht

theorem err_variance (f g : T × X → W) :
    variance (err f g) ≤ (𝔼 t, variance (err (fun x => f (t,x)) (fun x => g (t,x)))) +
      𝔼 x, variance (err (fun t => f (t,x)) (fun t => g (t,x))) := by
  rw [err_product]
  apply variance_step (fun t x => miss (f (t,x)) (g (t,x)))
  intro t x
  unfold miss
  split <;> simp

omit [Nonempty T] in
theorem line_variance {ρ : ℝ} (hρ : 0 ≤ ρ) (f g h : T → W) (hd : g = h ∨ 1 ≤ err g h + ρ) :
    variance (err f g) ≤ 2*err f h + ρ := by
  have hn := err_nn f h
  unfold variance
  rcases hd with rfl | he
  · nlinarith
  have ht := err_triangle g f h
  rw [err_comm g f] at ht
  nlinarith only [ht,he,hn,sq_nonneg (1 - err f g)]

omit [Nonempty T] in
/-- Select u slices of small combined error. The threshold increases
by one unit τ as the dimension decreases by one. -/
theorem select_slices {u b : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hcard : (b+1)*u < Fintype.card T)
    (E : T → ℝ) (hn : ∀ t, 0 ≤ E t) (he : (𝔼 t, E t) ≤ b*τ) :
    ∃ S : Finset T, S.card = u ∧ ∀ t ∈ S, E t ≤ ((b:ℝ)+1)*τ := by
  let S := univ.filter fun t => E t ≤ ((b:ℝ)+1)*τ
  have hs : u ≤ S.card := by
    by_contra! hl
    have hb : (S.card:ℝ)*((b:ℝ)+1) < Fintype.card T := by
      rw [mul_comm]
      exact_mod_cast (Nat.mul_lt_mul_of_pos_left hl (Nat.succ_pos b)).trans hcard
    have ht (t : T) : ((b:ℝ)+1)*τ ≤ E t + (if t ∈ S then ((b:ℝ)+1)*τ else 0) := by
      by_cases hm : t ∈ S
      · rw [if_pos hm]
        linarith only [hn t]
      rw [if_neg hm,add_zero]
      exact le_of_not_ge fun h => hm (mem_filter.mpr ⟨mem_univ _,h⟩)
    have ho := sum_le_sum (s:=univ) (fun t _ => ht t)
    rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← Fintype.card_mul_expect,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at ho
    have ha := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (Fintype.card T))
    linarith only [ho,ha,mul_lt_mul_of_pos_right hb hτ]
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hs
  exact ⟨R,hc,fun _ ht => (mem_filter.mp (hr ht)).2⟩

#print axioms err_variance
#print axioms select_slices
end AxisFit
