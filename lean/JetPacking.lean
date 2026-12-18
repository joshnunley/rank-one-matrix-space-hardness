import PrefixSelection
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Jet
variable {K : Type*} [Field K] {r m w h : ℕ}

/-- Finite polynomial substitution, with coefficients starting at zero. -/
def substAt (z : K[X]) : ℕ → (ℕ → K[X]) → K[X]
  | 0, _ => 0
  | n+1, f => f 0 + z * substAt z n (fun i => f (i+1))

theorem digit {z : K[X]} (hz : z ≠ 0) {f g : ℕ → K[X]}
    (he : substAt z m f = substAt z m g) (i : ℕ) (hi : i < m)
    (hc : ∀ j < i, f j = g j) : z ∣ f i - g i := by
  induction m generalizing f g i with
  | zero => omega
  | succ m ih =>
    rw [substAt,substAt] at he
    cases i with
    | zero =>
      refine ⟨substAt z m (fun i => g (i+1)) - substAt z m (fun i => f (i+1)),?_⟩
      rw [mul_sub]
      rw [sub_eq_sub_iff_add_eq_add,add_comm _ (g 0)]
      exact he
    | succ i =>
      rw [hc 0 (by omega)] at he
      exact ih (mul_left_cancel₀ hz (add_left_cancel he)) i (by omega)
        (fun j hj => hc (j+1) (by omega))

def pack (r w : ℕ) (f : ℕ → K[X]) := substAt (X^w) r f

theorem pack_inj {f g : ℕ → K[X]}
    (hf : ∀ j < r, (f j).natDegree < w) (hg : ∀ j < r, (g j).natDegree < w)
    (he : pack r w f = pack r w g) : ∀ i < r, f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hd := digit (pow_ne_zero _ (X_ne_zero (R:=K))) he i hi
      (fun j hj => ih j hj (by omega))
    by_contra hn
    have ht := natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
    rw [natDegree_X_pow] at ht
    exact ht.not_gt ((natDegree_sub_le _ _).trans_lt (max_lt (hf i hi) (hg i hi)))

theorem pack_deg {f : ℕ → K[X]} (hr : 0 < r) (hf : ∀ j < r, (f j).natDegree < w) :
    (pack r w f).natDegree < r*w := by
  unfold pack
  induction r generalizing f with
  | zero => omega
  | succ r ih =>
    rw [substAt,Nat.succ_mul]
    rcases r with _ | r
    · simpa [substAt] using hf 0 (by omega)
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have := hf 0 (by omega)
      omega
    · refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow,add_comm]
      exact Nat.add_lt_add_right (ih (f:=fun i => f (i+1)) (by omega)
        (fun j hj => hf (j+1) (by omega))) _

theorem pack_dvd {f g : ℕ → K[X]} {z : K[X]}
    (hd : ∀ j < r, z ∣ f j - g j) : z ∣ pack r w f - pack r w g := by
  unfold pack
  induction r generalizing f g with
  | zero => simp [substAt]
  | succ r ih =>
    rw [substAt,substAt,add_sub_add_comm,← mul_sub]
    exact dvd_add (hd 0 (by omega)) (dvd_mul_of_dvd_right
      (ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) (fun j hj => hd (j+1) (by omega))) _)

theorem jet_eq_of_dvd {f g : K[X]} {a : K} (hd : (X-C a)^h ∣ f-g) :
    jet h a f = jet h a g := by
  by_cases he : f = g
  · rw [he]
  funext i
  have ht := (le_rootMultiplicity_iff (sub_ne_zero.mpr he)).mpr hd
  have hr := isRoot_iterate_derivative_of_lt_rootMultiplicity (i.isLt.trans_le ht)
  rw [IsRoot,iterate_derivative_sub,eval_sub] at hr
  exact sub_eq_zero.mp hr

variable {A B : Type*} [Fintype K] {S : Finset A} {p l : ℕ}

/-- A tuple with r entries, m coefficients per entry and each
coefficient of degree below w. The map φ may retain extra information.
Equality of its outputs must imply equality of each substituted entry. -/
theorem coordinate_collisions [CharP K p] (φ : K → A → B) (f : A → ℕ → ℕ → K[X])
    (hr : 0 < r) (hD : r*w ≤ p) (hh : h < p) (hl : l < p)
    (hdeg : ∀ x ∈ S, ∀ j < r, ∀ i < m, (f x j i).natDegree < w)
    (hcount : S.card * Fintype.card K < (l+1)^(h+1))
    (hbound : bound (r*w) h l < Fintype.card K)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ j < r, ∀ i < m, f x j i = f y j i) → x = y)
    (hout : ∀ x ∈ S, ∀ y ∈ S, ∀ a, φ a x = φ a y → ∀ j < r,
      substAt ((X-C a)^h) m (f x j) = substAt ((X-C a)^h) m (f y j)) :
    ∑ a : K, (conflict S (φ a)).card ≤ 2 * (S.card * (m * bound (r*w) h l)) := by
  let c (i : ℕ) (x : A) := pack r w (fun j => f x j i)
  have hd : ∀ x ∈ S, ∀ i < m, ∀ j < r, (f x j i).natDegree < w :=
    fun x hx i hi j hj => hdeg x hx j hj i hi
  have hu : ∀ x ∈ S, ∀ y ∈ S, ∀ i < m, c i x = c i y → ∀ j < r, f x j i = f y j i :=
    fun x hx y hy i hi he => pack_inj (hd x hx i hi) (hd y hy i hi) he
  apply prefix_collisions (c:=c) hD hh hl
    (fun i hi x hx => pack_deg hr (hd x hx i hi)) hcount hbound
  · intro x hx y hy he
    exact hinj x hx y hy (fun j hj i hi => hu x hx y hy i hi (he i hi) j hj)
  intro x hx y hy a he i hi hc
  apply jet_eq_of_dvd
  apply pack_dvd
  intro j hj
  exact digit (pow_ne_zero _ (X_sub_C_ne_zero a)) (hout x hx y hy a he j hj) i hi
    (fun t ht => hu x hx y hy t (ht.trans hi) (hc t ht) j hj)

#print axioms coordinate_collisions
end Jet
