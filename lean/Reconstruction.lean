import GluePair
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic

noncomputable section
open scoped Classical BigOperators
open Finset WeightedTables
namespace Reconstruction

variable {I : Type*} [Fintype I] [Nonempty I]

theorem pick (f : I → ℝ) : ∃ i, f i ≤ 𝔼 j, f j := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  exact ⟨i, le_expect univ_nonempty hi⟩

/-- Averaging over all pairs is convenient. Repeated indices cost at
most M / |I| since that pair may use the empty table. -/
theorem average (size : I → ℝ) (U : I → I → ℝ) (W E : I → I → I → ℝ)
    (M b e : ℝ) (hd : M / Fintype.card I ≤ b)
    (hu : (𝔼 i, 𝔼 j, U i j) ≤ 2*b + e)
    (hw : (𝔼 i, 𝔼 j, 𝔼 k, W i j k) ≤ 4*b)
    (he : ∀ i j k, E i j k + size i ≤ size k + U i j +
      2*(U i k + U j k + W i j k) + (if i = j then M else 0)) :
    ∃ i j, (𝔼 k, E i j k) ≤ 19*b + 5*e := by
  have h := Finset.expect_le_expect (s := univ) fun i _ =>
    Finset.expect_le_expect (s := univ) fun j _ =>
      Finset.expect_le_expect (s := univ) fun k _ => he i j k
  have diag (i : I) : (𝔼 j, if i = j then M else (0 : ℝ)) = M / Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  simp only [expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, diag] at h
  obtain ⟨i,hi⟩ := pick (fun i => 𝔼 j, 𝔼 k, E i j k)
  obtain ⟨j,hj⟩ := pick (fun j => 𝔼 k, E i j k)
  refine ⟨i,j,?_⟩
  linarith only [hd, hu, hw, h, hi, hj]

variable {V F B : Type*} {A : I → Type*} [Field F] [∀ i, Fintype (A i)]
variable (R : Cover I V A B) (H : ∀ i, A i → F)
variable [Fintype B]

omit [Nonempty I] [Fintype I] in
theorem loss_le (i j : I) :
    lost R H i j ≤ (collisions (R.pair i j) (H i)).card +
      (collisions (R.pair j i) (H j)).card +
      Δ (push (R.pair i j) (H i)) (push (R.pair j i) (H j)) := by
  have := matching_bound (R.pair i j) (R.pair j i) (H i) (H j)
  unfold lost
  omega

def Compare (e : ℝ) : Prop :=
  ∀ i j, (Δ (push (R.pair i j) (H i)) (push (R.pair j i) (H j)) : ℝ) ≤ e

theorem lost_average {b e : ℝ}
    (hc : ∀ i, (𝔼 j, ((collisions (R.pair i j) (H i)).card : ℝ)) ≤ b)
    (he : Compare R H e) :
    (𝔼 i, 𝔼 j, (lost R H i j : ℝ)) ≤ 2*b+e := by
  let c := fun i j => ((collisions (R.pair i j) (H i)).card : ℝ)
  have h (i j) : (lost R H i j : ℝ) ≤ c i j + c j i + e := by
    have hl := Nat.cast_le (α := ℝ) |>.mpr (loss_le R H i j)
    simp only [Nat.cast_add] at hl
    exact hl.trans (add_le_add le_rfl (he i j))
  have ha : (𝔼 i, 𝔼 j, c i j) ≤ b :=
    expect_le univ_nonempty fun i _ => hc i
  have hb : (𝔼 i, 𝔼 j, c j i) ≤ b := by
    rw [expect_comm]
    exact ha
  have ht := Finset.expect_le_expect (s := univ) fun i _ =>
    Finset.expect_le_expect (s := univ) fun j _ => h i j
  simp only [expect_add_distrib, Fintype.expect_const] at ht
  linarith only [ha,hb,ht]

/-- Average fraction of labels that collide in the family of
projections. Indices already present may use the identity. -/
def Sparse {S T : Type*} [Fintype S] (F : Type*) [Field F]
    (f : I → S → T) (M : ℕ) (μ : ℝ) : Prop :=
  ∀ x : S → F, (supp x).card ≤ M →
    (𝔼 i, ((collisions (f i) x).card : ℝ)) ≤ μ * (supp x).card

theorem difference_card {S : Type*} [Fintype S] (x y : S → F) :
    (supp (x-y)).card ≤ (supp x).card + (supp y).card := by
  refine (card_le_card ?_).trans (card_union_le (supp x) (supp y))
  intro a ha
  by_cases h : x a = 0
  · exact mem_union.mpr (.inr (mem_supp.mpr (fun e => mem_dif.mp ha (h.trans e.symm))))
  · exact mem_union.mpr (.inl (mem_supp.mpr h))

theorem sparse_control {S T : Type*} [Fintype S] [Fintype T] {M : ℕ} {μ : ℝ}
    (f : I → S → T) (hf : Sparse F f (2*M) μ)
    {x y : S → F} (hx : (supp x).card ≤ M) (hy : (supp y).card ≤ M) :
    (1-μ) * (Δ x y : ℝ) ≤ 𝔼 i, (Δ (push (f i) x) (push (f i) y) : ℝ) := by
  have hc := hf (x-y) ((difference_card x y).trans (by omega))
  have h (i : I) : (Δ x y : ℝ) ≤ (Δ (push (f i) x) (push (f i) y) : ℝ) +
      ((collisions (f i) (x-y)).card : ℝ) := by
    have hs := survivors (f i) (x-y)
    rw [push_sub] at hs
    unfold Δ
    exact_mod_cast hs
  have ha := le_expect univ_nonempty (fun i _ => h i)
  rw [expect_add_distrib] at ha
  change _ ≤ μ * (Δ x y : ℝ) at hc
  linarith only [ha,hc]

variable [Fintype V]

def errorAt (P : V → F) (i : I) : ℝ := Δ (push (R.see i) P) (H i)

omit [Nonempty I] [Fintype I] in
theorem via_overlap {e : ℝ} (he : Compare R H e) (P : V → F) (i j : I) :
    (Δ (push (R.pair i j) (push (R.see i) P)) (push (R.pair i j) (H i)) : ℝ) ≤
      errorAt R H P j + e := by
  have hp : push (R.pair i j) (push (R.see i) P) =
      push (R.pair j i) (push (R.see j) P) := by
    rw [push_comp, push_comp]
    exact congrArg (fun f => push f P) (funext (R.consistent i j))
  rw [hp]
  have h := triangle (push (R.pair j i) (push (R.see j) P))
    (push (R.pair j i) (H j)) (push (R.pair i j) (H i))
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (distance_contraction _ _ _)) (he j i)

theorem pointwise {e μ : ℝ} {M : ℕ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1/10)
    (hs : ∀ i, Sparse F (R.pair i) (2*M) μ)
    (he : Compare R H e) (hm : ∀ i, (supp (H i)).card ≤ M)
    (P : V → F) (hp : (supp P).card ≤ M)
    (ha : (𝔼 j, errorAt R H P j) ≤ 19*(μ*M) + 5*e)
    (i : I) : errorAt R H P i ≤ 64*(μ*M+e) := by
  have hx := sparse_control (R.pair i) (hs i)
    ((contraction (R.see i) P).trans hp) (hm i)
  have ht := hx.trans (Finset.expect_le_expect fun j _ => via_overlap R H he P i j)
  rw [expect_add_distrib, Fintype.expect_const] at ht
  have h1 : 0 ≤ e := le_trans (Nat.cast_nonneg _) (he i i)
  have h2 : 0 ≤ errorAt R H P i := Nat.cast_nonneg _
  change (1-μ)*errorAt R H P i ≤ _ at ht
  have hm' := mul_nonneg hμ0 (Nat.cast_nonneg (α := ℝ) M)
  nlinarith only [ht, ha, hm', h1, mul_nonneg (sub_nonneg.mpr hμ) h2]

variable [∀ i, Nonempty (A i)]

/-- Weighted agreement with the constant of Hair and Sahai, Lemma 4.1.
The two numerical inputs concern the collision frequencies on pairs
and triples. The join and overlap hypotheses are in Cover. -/
theorem reconstruct {e μ : ℝ} {M : ℕ}
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1/10) (hsize : (M : ℝ) / Fintype.card I ≤ μ*M)
    (hs : ∀ i, Sparse F (R.pair i) (2*M) μ)
    (ht : (𝔼 i, 𝔼 j, 𝔼 k, (tripleLoss R H i j k : ℝ)) ≤ 4*(μ*M))
    (he : Compare R H e) (hm : ∀ i, (supp (H i)).card ≤ M) :
    ∃ P : V → F, (supp P).card ≤ M ∧ ∀ k, errorAt R H P k ≤ 64*(μ*M+e) := by
  have hb (i : I) : (𝔼 j, ((collisions (R.pair i j) (H i)).card : ℝ)) ≤ μ*M :=
    (hs i (H i) (by have := hm i; omega)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm i)) hμ0)
  have hl := lost_average R H hb he
  have h (i j : I) : ∃ P : V → F, (supp P).card ≤ M ∧ ∀ k,
      Δ (push (R.see k) P) (H k) + (supp (H i)).card ≤
      (supp (H k)).card + lost R H i j +
      2 * (lost R H i k + lost R H j k + tripleLoss R H i j k) +
        (if i = j then M else 0) := by
    by_cases hij : i = j
    · refine ⟨0, by simp [supp], fun k => ?_⟩
      have h0 : push (R.see k) (0 : V → F) = 0 := by funext; simp [push]
      have hΔ : Δ (0 : A k → F) (H k) = (supp (H k)).card := by
        unfold Δ
        congr 1
        ext a
        rw [mem_dif, mem_supp, ne_comm]
        rfl
      rw [h0, hΔ, if_pos hij]
      have := hm i
      omega
    · obtain ⟨P,hp,hk⟩ := glue_pair R H i j hij
      exact ⟨P,hp.trans (hm i),fun k => (hk k).trans (Nat.le_add_right _ _)⟩
  choose P hP hPi using h
  obtain ⟨i,j,havg⟩ := average
    (fun i => ((supp (H i)).card : ℝ))
    (fun i j => (lost R H i j : ℝ))
    (fun i j k => (tripleLoss R H i j k : ℝ))
    (fun i j k => errorAt R H (P i j) k)
    M (μ*M) e hsize hl ht (by
      intro i j k
      have hh := hPi i j k
      by_cases heq : i = j
      · simp only [errorAt, if_pos heq]
        rw [if_pos heq] at hh
        exact_mod_cast hh
      · simp only [errorAt, if_neg heq]
        rw [if_neg heq] at hh
        exact_mod_cast hh)
  exact ⟨P i j,hP i j,pointwise R H hμ0 hμ hs he hm (P i j) (hP i j) havg⟩

end Reconstruction

#print axioms Reconstruction.reconstruct
#print axioms Reconstruction.sparse_control
