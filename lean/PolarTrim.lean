import JetPacking
import Mathlib.Algebra.Polynomial.Taylor
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Jet
variable {K : Type*} [Field K] {d t p : ℕ}

/-- The polar derivative at a, up to sign. On the Taylor basis at
a it scales coefficient i by i-d, so drops the top coefficient. -/
def lower (d : ℕ) (a : K) (f : K[X]) := (X-C a)*derivative f - C (d:K)*f

theorem lower_coeff (d : ℕ) (a : K) (f : K[X]) (i : ℕ) :
    (taylor a (lower d a f)).coeff i = ((i:K)-d)*(taylor a f).coeff i := by
  have he : taylor a (derivative f) = derivative (taylor a f) := by
    simp [taylor_apply,derivative_comp]
  rw [lower,map_sub,taylor_mul,taylor_mul,map_sub,taylor_X,taylor_C,taylor_C,
    add_sub_cancel_right,he,coeff_sub,coeff_C_mul]
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring

theorem lower_deg (hd : 0 < d) (a : K) {f : K[X]} (hf : f.natDegree < d+1) :
    (lower d a f).natDegree < d := by
  rw [← natDegree_taylor _ a]
  by_contra! hn
  have hz : taylor a (lower d a f) ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hn
    omega
  apply leadingCoeff_ne_zero.mpr hz
  rw [leadingCoeff,lower_coeff]
  rcases hn.eq_or_lt with he | he
  · rw [← he,sub_self,zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt,mul_zero]
    rw [natDegree_taylor]
    omega

/-- Trim t coordinates from a space of polynomials of degree below
d+t, retaining d. -/
def trim (d : ℕ) : ℕ → K → K[X] → K[X]
  | 0, _, f => f
  | t+1, a, f => trim d t a (lower (d+t) a f)

theorem trim_sub (d t : ℕ) (a : K) (f g : K[X]) :
    trim d t a (f-g) = trim d t a f - trim d t a g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    have he : lower (d+t) a (f-g) = lower (d+t) a f - lower (d+t) a g := by
      simp only [lower,map_sub,mul_sub]
      ring
    rw [trim,he,ih]
    rfl

theorem trim_deg (hd : 0 < d) (a : K) {f : K[X]} (hf : f.natDegree < d+t) :
    (trim d t a f).natDegree < d := by
  induction t generalizing f with
  | zero => exact hf
  | succ t ih => exact ih (lower_deg (by omega) a hf)

theorem trim_low [CharP K p] (hp : d+t ≤ p) (a : K) (f : K[X]) (i : ℕ) (hi : i < d) :
    (taylor a (trim d t a f)).coeff i = 0 ↔ (taylor a f).coeff i = 0 := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    have hn : (i:K) - ↑(d+t) ≠ 0 := sub_ne_zero.mpr (fun he =>
      (show i ≠ d+t by omega) (CharP.natCast_injOn_Iio K p
        (show i < p by omega) (show d+t < p by omega) he))
    rw [trim,ih (by omega),lower_coeff,mul_eq_zero,or_iff_right hn]

theorem trim_zero [CharP K p] (hd : 0 < d) (hp : d+t ≤ p) (a : K) {f : K[X]}
    (hf : f.natDegree < d+t) : trim d t a f = 0 ↔ (X-C a)^d ∣ f := by
  constructor
  · intro he
    have hdiv : X^d ∣ taylor a f := X_pow_dvd_iff.mpr fun i hi =>
      (trim_low hp a f i hi).mp (by rw [he,map_zero,coeff_zero])
    obtain ⟨g,hg⟩ := hdiv
    apply_fun taylor (-a) at hg
    rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
      map_neg,← sub_eq_add_neg] at hg
    exact ⟨_,hg⟩
  · rintro ⟨g,hg⟩
    have hdiv : X^d ∣ taylor a f := by
      rw [hg,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
      exact dvd_mul_right _ _
    apply (taylor_eq_zero a _).mp
    ext i
    rw [coeff_zero]
    by_cases hi : i < d
    · exact (trim_low hp a f i hi).mpr (X_pow_dvd_iff.mp hdiv i hi)
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_taylor]
    exact (trim_deg hd a hf).trans_le (le_of_not_gt hi)

theorem trim_div {m : ℕ} (d t : ℕ) (a b : K) {f : K[X]}
    (hf : (X-C b)^(m+t) ∣ f) : (X-C b)^m ∣ trim d t a f := by
  induction t generalizing f with
  | zero => exact hf
  | succ t ih =>
    rw [trim]
    apply ih
    unfold lower
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      have he := pow_sub_one_dvd_derivative_of_pow_dvd hf
      rw [show m+(t+1)-1=m+t by omega] at he
      exact he
    · apply dvd_mul_of_dvd_right
      exact dvd_trans (pow_dvd_pow _ (by omega)) hf

theorem trim_jet [CharP K p] (hd : 0 < d) (hp : d+t ≤ p) {f g : K[X]}
    (hf : f.natDegree < d+t) (hg : g.natDegree < d+t)
    (a : K) (he : trim d t a f = trim d t a g) :
    jet d a f = jet d a g := by
  apply jet_eq_of_dvd
  apply (trim_zero hd hp a ((natDegree_sub_le _ _).trans_lt (max_lt hf hg))).mp
  rw [trim_sub,he,sub_self]

theorem two_kernels (ht : t ≤ d) {a b : K} (hne : a ≠ b)
    {f : K[X]} (hf : f.natDegree < d+t)
    (ha : (X-C a)^d ∣ f) (hb : (X-C b)^d ∣ f) : f = 0 := by
  have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  by_contra hn
  have he := natDegree_le_of_dvd (hc.pow.mul_dvd ha hb) hn
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at he
  omega

/-- Three distinct restriction kernels form a direct sum. This is
the overlap property needed to reconstruct from three indices. -/
theorem three_kernels [CharP K p] (ht : t ≤ d) (hp : d+t+t ≤ p) (hd : 0 < d)
    {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {f g : K[X]} (hf : f.natDegree < d+t+t) (hg : g.natDegree < d+t+t)
    (hfa : (X-C a)^(d+t) ∣ f) (hgb : (X-C b)^(d+t) ∣ g)
    (hc : (X-C c)^(d+t) ∣ f-g) : f = 0 ∧ g = 0 := by
  have he : trim (d+t) t c f = trim (d+t) t c g := by
    rw [← sub_eq_zero,← trim_sub]
    exact (trim_zero (by omega) hp c ((natDegree_sub_le _ _).trans_lt (max_lt hf hg))).mpr hc
  have hz : trim (d+t) t c f = 0 := by
    refine two_kernels ht hab (trim_deg (by omega) c hf) (trim_div _ _ _ _ hfa) ?_
    rw [he]
    exact trim_div _ _ _ _ hgb
  exact ⟨two_kernels (by omega) hac hf hfa ((trim_zero (by omega) hp c hf).mp hz),
    two_kernels (by omega) hbc hg hgb ((trim_zero (by omega) hp c hg).mp (he.symm.trans hz))⟩

#print axioms three_kernels
#print axioms trim_jet
end Jet
