import AxisTensor
import Mathlib.LinearAlgebra.Lagrange
open Polynomial Finset
open scoped Classical BigOperators
noncomputable section
namespace AxisFit
variable {K T : Type} [Field K] {m B : ℕ}

def lines (v : T → K) (m B : ℕ) : Submodule K (T → Fin m → K) where
  carrier := {f | ∀ j, ∃ p : K[X], p.degree < ↑(B+1) ∧ ∀ t, eval (v t) p = f t j}
  zero_mem' := by
    intro j
    exact ⟨0,by simp,by simp⟩
  add_mem' := by
    intro f g hf hg j
    obtain ⟨p,hp,he⟩ := hf j
    obtain ⟨q,hq,hh⟩ := hg j
    exact ⟨p+q,(degree_add_le _ _).trans_lt (max_lt hp hq),fun t => by simp [he,hh]⟩
  smul_mem' := by
    intro a f hf j
    obtain ⟨p,hp,he⟩ := hf j
    exact ⟨a • p,(degree_smul_le _ _).trans_lt hp,fun t => by simp [he]⟩

theorem interpolation {v : T → K} (hv : Function.Injective v)
    (S : Finset T) (hS : S.card = B+1) :
    ∃ a : T → T → K, (∀ y : T → Fin m → K,
      (fun s => ∑ t ∈ S, a s t • y t) ∈ lines v m B) ∧
      ∀ y ∈ lines v m B, ∀ s, ∑ t ∈ S, a s t • y t = y s := by
  let a := fun s t => eval (v s) (Lagrange.basis S v t)
  have he (y : T → Fin m → K) (j : Fin m) (s : T) :
      eval (v s) (Lagrange.interpolate S v (fun t => y t j)) = (∑ t ∈ S, a s t • y t) j := by
    change evalRingHom (v s) _ = _
    rw [Lagrange.interpolate_apply,map_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro t _
    simp [a,mul_comm]
  refine ⟨a,?_,?_⟩
  · intro y j
    exact ⟨_,by rw [← hS]; exact Lagrange.degree_interpolate_lt _ hv.injOn,he y j⟩
  intro y hy s
  funext j
  obtain ⟨p,hp,hf⟩ := hy j
  rw [← hS] at hp
  rw [← he,← Lagrange.eq_interpolate_of_eval_eq (fun t => y t j) hv.injOn hp (fun t _ => hf t),hf]

variable [Fintype T] [Nonempty T]

theorem far_of_interpolation {W : Type} [AddCommGroup W] [Module K W] (L : Submodule K (T → W))
    (hi : ∀ S : Finset T, S.card = B+1 → ∃ a : T → T → K,
      ∀ y ∈ L, ∀ s, ∑ t ∈ S, a s t • y t = y s)
    (f : T → W) (hf : f ∈ L) (g : T → W) (hg : g ∈ L) :
    f = g ∨ 1 ≤ err f g + (B:ℝ)/Fintype.card T := by
  let S := univ.filter (fun t => f t = g t)
  by_cases hs : B+1 ≤ S.card
  · obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hs
    obtain ⟨a,ha⟩ := hi U hc
    left
    funext s
    rw [← ha f hf s,← ha g hg s]
    apply sum_congr rfl
    intro t ht
    rw [(mem_filter.mp (hu ht)).2]
  right
  have hz : ∀ t, (if t ∈ S then (1:ℝ) else 0) + miss (f t) (g t) = 1 := by
    intro t
    by_cases h : f t = g t <;> simp [S,miss,h,mem_filter]
  have ht := sum_congr (s₁:=univ) rfl (fun t _ => hz t)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at ht
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  rw [err,Fintype.expect_eq_sum_div_card,← add_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  linarith only [ht,Nat.cast_le (α:=ℝ) |>.mpr (show S.card ≤ B by omega)]

def polynomialAxis {v : T → K} (hv : Function.Injective v) (m B : ℕ) :
    Axis K T (Fin m → K) where
  L := lines v m B
  u := B+1
  pos := Nat.succ_pos _
  ρ := (B:ℝ)/Fintype.card T
  nn := by positivity
  far := far_of_interpolation _ (fun S hS => by
    obtain ⟨a,_,ha⟩ := interpolation (m:=m) hv S hS
    exact ⟨a,ha⟩)
  interpolate := interpolation hv

/-- Lemma 3.3 on a recursively presented grid. The conclusion is a
member of the tensor product of the evaluation codes on the axes. -/
theorem fit {X : Type} [Fintype X] [Nonempty X] {v : T → K} (hv : Function.Injective v)
    {C : Submodule K (X → Fin m → K)} {f : X → Fin m → K} {E : ℝ} {n : ℕ}
    (ht : (polynomialAxis hv m B).Test C f E n) (hn : 0 < n)
    (hq : 128*n*(B+1)^2 ≤ Fintype.card T) (he : E ≤ 1/(64*(n:ℝ)*(B+1))) :
    ∃ g ∈ C, err f g ≤ 4*E + 2*n*(B:ℝ)/Fintype.card T := by
  have hc : (n+n)*(B+1) < Fintype.card T := by
    refine lt_of_lt_of_le ?_ hq
    nlinarith [show 0 < n*(B+1) by positivity,show 0 ≤ n*B^2 by omega]
  have hρ : (n:ℝ) * ((B:ℝ) / Fintype.card T) ≤ 1/(32*↑(B+1:ℕ)) := by
    have hh : 32*n*B*(B+1) ≤ Fintype.card T := by
      refine le_trans ?_ hq
      nlinarith [show 0 ≤ n*B by omega,show 0 ≤ n*B^2 by omega]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have ht' := Nat.cast_le (α:=ℝ) |>.mpr hh
    simp only [Nat.cast_mul,Nat.cast_ofNat] at ht'
    linarith only [ht']
  obtain ⟨g,hg,hfit⟩ := ht.fit hn hc hρ (by simpa [polynomialAxis] using he)
  refine ⟨g,hg,?_⟩
  rw [mul_div_assoc]
  exact hfit

#print axioms fit
end AxisFit
