import AxisVariance
open Finset
open scoped Classical BigOperators
noncomputable section
namespace AxisFit

variable {K T W X : Type} [Field K] [AddCommGroup W] [Module K W] [Fintype T] [Fintype X]

/-- A linear line code of agreement at most ρ with linear interpolation
from any u positions. -/
structure Axis (K T W : Type) [Field K] [AddCommGroup W] [Module K W] [Fintype T] where
  L : Submodule K (T → W)
  u : ℕ
  pos : 0 < u
  ρ : ℝ
  nn : 0 ≤ ρ
  far : ∀ f ∈ L, ∀ g ∈ L, f = g ∨ 1 ≤ err f g + ρ
  interpolate : ∀ S : Finset T, S.card = u → ∃ a : T → T → K,
    (∀ y : T → W, (fun s => ∑ t ∈ S, a s t • y t) ∈ L) ∧
    ∀ y ∈ L, ∀ s, ∑ t ∈ S, a s t • y t = y s

namespace Axis
variable (A : Axis K T W)

def tensor (C : Submodule K (X → W)) : Submodule K (T × X → W) where
  carrier := {f | (∀ t, (fun x => f (t,x)) ∈ C) ∧ ∀ x, (fun t => f (t,x)) ∈ A.L}
  zero_mem' := ⟨fun _ => C.zero_mem,fun _ => A.L.zero_mem⟩
  add_mem' := fun hf hg => ⟨fun t => C.add_mem (hf.1 t) (hg.1 t),
    fun x => A.L.add_mem (hf.2 x) (hg.2 x)⟩
  smul_mem' := fun c _ hf => ⟨fun t => C.smul_mem c (hf.1 t),
    fun x => A.L.smul_mem c (hf.2 x)⟩

variable [Nonempty T] [Nonempty X] {C : Submodule K (X → W)} {f : T × X → W}
  {q : X → T → W} {E : T → ℝ} {θ : ℝ}

def cross (f : T × X → W) (q : X → T → W) (t : T) :=
  err (fun x => f (t,x)) (fun x => q x t)

omit [Nonempty T] [Nonempty X] [AddCommGroup W] [Module K W] in
theorem cross_flip (f : T × X → W) (q : X → T → W) :
    (𝔼 t, cross f q t) = 𝔼 x, err (fun t => f (t,x)) (q x) := by
  unfold cross err
  rw [expect_comm]

omit [Nonempty T] [Nonempty X] in
theorem fit_patch {S : Finset T} (hS : S.card = A.u) (hq : ∀ x, q x ∈ A.L)
    (Y : T → X → W) (hy : ∀ t ∈ S, Y t ∈ C) :
    ∃ g ∈ A.tensor C, ∀ s, err (fun x => q x s) (fun x => g (s,x)) ≤
      ∑ t ∈ S, err (fun x => q x t) (Y t) := by
  obtain ⟨a,ha,hb⟩ := A.interpolate S hS
  let g : T × X → W := fun z => ∑ t ∈ S, a z.1 t • Y t z.2
  refine ⟨g,⟨?_,fun x => ha (fun t => Y t x)⟩,?_⟩
  · intro t
    have he : (fun x => g (t,x)) = ∑ s ∈ S, a t s • Y s := by
      funext x
      simp only [g,Finset.sum_apply,Pi.smul_apply]
    rw [he]
    exact C.sum_mem (fun s hs => C.smul_mem _ (hy s hs))
  intro s
  unfold err
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  change miss (q x s) (g (s,x)) ≤ ∑ t ∈ S, miss (q x t) (Y t x)
  by_cases he : ∀ t ∈ S, q x t = Y t x
  · have hg : g (s,x) = q x s := by
      refine Eq.trans ?_ (hb (q x) (hq x) s)
      apply sum_congr rfl
      intro t ht
      rw [he t ht]
    rw [hg,miss,if_pos rfl]
    exact sum_nonneg fun _ _ => miss_nn _ _
  simp only [not_forall] at he
  obtain ⟨t,ht,hn⟩ := he
  refine le_trans ?_ (single_le_sum (f:=fun t => miss (q x t) (Y t x))
    (fun _ _ => miss_nn _ _) ht)
  change miss (q x s) (g (s,x)) ≤ miss (q x t) (Y t x)
  unfold miss
  rw [if_neg hn]
  split <;> norm_num

omit [Nonempty X] in
theorem rough (hθ : 0 ≤ θ) (hsmall : A.u * θ ≤ 1/16)
    {S : Finset T} (hS : S.card = A.u) (hq : ∀ x, q x ∈ A.L)
    (hc : (𝔼 t, cross f q t) ≤ θ)
    (hs : ∀ t ∈ S, cross f q t ≤ θ ∧
      ∃ y ∈ C, err (fun x => f (t,x)) y ≤ 6*θ) :
    ∃ g ∈ A.tensor C, err f g ≤ 1/2 := by
  have ht (t : T) : ∃ y ∈ C, t ∈ S → err (fun x => f (t,x)) y ≤ 6*θ := by
    by_cases hm : t ∈ S
    · obtain ⟨y,hy,he⟩ := (hs t hm).2
      exact ⟨y,hy,fun _ => he⟩
    exact ⟨0,C.zero_mem,fun h => (hm h).elim⟩
  choose Y hy he using ht
  obtain ⟨g,hg,hh⟩ := A.fit_patch hS hq Y (fun t _ => hy t)
  have hline (s : T) : err (fun x => f (s,x)) (fun x => g (s,x)) ≤
      cross f q s + A.u * (7*θ) := by
    refine (err_triangle _ (fun x => q x s) _).trans
      (add_le_add le_rfl ((hh s).trans ?_))
    rw [← hS,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro t ht
    refine (err_triangle _ (fun x => f (t,x)) _).trans ?_
    rw [err_comm (fun x => q x t)]
    change cross f q t + _ ≤ _
    linarith only [(hs t ht).1,he t ht]
  have h := expect_le_expect (s:=univ) (fun t _ => hline t)
  rw [expect_add_distrib,Fintype.expect_const] at h
  refine ⟨g,hg,?_⟩
  rw [err_product]
  have hu : (1:ℝ) ≤ A.u := by exact_mod_cast A.pos
  linarith only [h,hc,hsmall,mul_le_mul_of_nonneg_right hu hθ]

theorem robust {n : ℕ} (hq : ∀ x, q x ∈ A.L)
    (hs : ∀ t, ∀ g ∈ C, variance (err (fun x => f (t,x)) g) ≤ 2 * E t + n * A.ρ)
    (g : T × X → W) (hg : g ∈ A.tensor C) :
    variance (err f g) ≤ 2 * (𝔼 t, (E t + cross f q t)) + ((n+1:ℕ):ℝ) * A.ρ := by
  have h1 := expect_le_expect (s:=univ) (fun t _ => hs t _ (hg.1 t))
  have h2 := expect_le_expect (s:=univ) fun x _ =>
    line_variance A.nn (fun t => f (t,x)) (fun t => g (t,x)) (q x)
      (A.far _ (hg.2 x) _ (hq x))
  refine (err_variance f g).trans ((add_le_add h1 h2).trans ?_)
  simp only [expect_add_distrib,← mul_expect,Fintype.expect_const,Nat.cast_succ,cross_flip]
  linarith

#print axioms rough
#print axioms robust
end Axis
end AxisFit
