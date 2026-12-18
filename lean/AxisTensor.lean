import AxisPatch
open Finset
open scoped Classical BigOperators
noncomputable section
namespace AxisFit.Axis
variable {K T W X : Type} [Field K] [AddCommGroup W] [Module K W]
  [Fintype T] [Nonempty T] [Fintype X] [Nonempty X]

/-- A grid built one axis at a time. E counts disagreement with the
given line prescriptions, summed over directions. -/
inductive Test (A : Axis K T W) : ∀ {X : Type} [Fintype X] [Nonempty X],
    Submodule K (X → W) → (X → W) → ℝ → ℕ → Prop
  | point (f : Unit → W) : Test A ⊤ f 0 0
  | layer {X : Type} [Fintype X] [Nonempty X] {C : Submodule K (X → W)}
      {f : T × X → W} {E : T → ℝ} {n : ℕ} {q : X → T → W}
      (hq : ∀ x, q x ∈ A.L)
      (slices : ∀ t, Test A C (fun x => f (t,x)) (E t) n) :
      Test A (A.tensor C) f (𝔼 t, (E t + cross f q t)) (n+1)

variable {A : Axis K T W} {C : Submodule K (X → W)} {f : X → W} {E θ τ : ℝ} {n b : ℕ}

theorem Test.nonneg (ht : Test A C f E n) : 0 ≤ E := by
  induction ht with
  | point => exact le_rfl
  | layer _ _ ih => exact expect_nonneg fun t _ => add_nonneg (ih t) (err_nn _ _)

theorem Test.variance_le (ht : Test A C f E n) :
    ∀ g ∈ C, variance (err f g) ≤ 2*E + n*A.ρ := by
  induction ht with
  | point f =>
    intro g _
    simp [err,variance,miss]
    split <;> norm_num
  | layer hq _ ih => exact fun g hg => robust A hq ih g hg

theorem Test.improve (ht : Test A C f E n) {g : X → W} (hg : g ∈ C) (he : err f g ≤ 1/2) :
    err f g ≤ 4*E + 2*n*A.ρ := by
  have hl := ht.variance_le g hg
  unfold variance at hl
  nlinarith only [hl,mul_le_mul_of_nonneg_left he (err_nn f g)]

/-- Use threshold bτ at this layer and (b+1)τ at the next.
The number of layers plus b is invariant. -/
theorem Test.half (ht : Test A C f E n) (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (hs : A.u * θ ≤ 1/16) (hρ : n*A.ρ ≤ θ)
    (hc : (b+n)*A.u < Fintype.card T) (hb : ((b:ℝ)+n)*τ ≤ θ) (he : E ≤ b*τ) :
    ∃ g ∈ C, err f g ≤ 1/2 := by
  induction ht generalizing b with
  | point f =>
    refine ⟨f,Submodule.mem_top,?_⟩
    simp [err,miss]
  | @layer X fi ne C f E n q hq slices ih =>
    have hb' : ((b:ℝ)+1)*τ ≤ θ := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hτ.le) hb
      simp
    have hv (t : T) : 0 ≤ E t + cross f q t := add_nonneg (slices t).nonneg (err_nn _ _)
    obtain ⟨S,hS,hgood⟩ := select_slices hτ
      (show (b+1)*A.u < Fintype.card T from
        (Nat.mul_le_mul_right A.u (by omega)).trans_lt hc) _ hv he
    have hz : (𝔼 t, cross f q t) ≤ θ := by
      refine le_trans (expect_le_expect fun t _ => le_add_of_nonneg_left (slices t).nonneg)
        (he.trans ?_)
      linarith
    apply A.rough hθ hs hS hq hz
    intro t ht
    have hcost := (hgood t ht).trans hb'
    have hp := (slices t).nonneg
    have hn : 0 ≤ cross f q t := err_nn _ _
    refine ⟨by linarith,?_⟩
    have hρ' : n*A.ρ ≤ θ := by
      rw [Nat.cast_succ] at hρ
      linarith only [hρ,A.nn]
    obtain ⟨g,hg,hfit⟩ := ih t hρ' (b:=b+1) (by rwa [show b+1+n=b+(n+1) by omega])
      (by rw [Nat.cast_succ]; rw [Nat.cast_succ] at hb; linarith only [hb])
      (by rw [Nat.cast_succ]; linarith only [hgood t ht,hn])
    exact ⟨g,hg,by linarith only [(slices t).improve hg hfit,hcost,hn,hρ']⟩

theorem Test.fit (ht : Test A C f E n) (hn : 0 < n)
    (hc : (n+n)*A.u < Fintype.card T)
    (hρ : n*A.ρ ≤ 1/(32*(A.u:ℝ))) (he : E ≤ 1/(64*(n:ℝ)*A.u)) :
    ∃ g ∈ C, err f g ≤ 4*E + 2*n*A.ρ := by
  have hu := A.pos
  let η : ℝ := 1/(64*(n:ℝ)*A.u)
  have hη : 0 < η := by unfold η; positivity
  have hkn : (n:ℝ) ≠ 0 := by positivity
  let θ : ℝ := 1/(32*(A.u:ℝ))
  have hθ : 0 < θ := by unfold θ; positivity
  have hs : A.u * θ ≤ 1/16 := by
    unfold θ
    field_simp
    norm_num
  have heθ : 2*η ≤ θ := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (64*(n:ℝ)*A.u)*η = 1 := by
      unfold η
      field_simp
    unfold θ
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [h2,mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (A.u:ℝ)*η by positivity)]
  have hz : (n:ℝ) * (η/n) = η := by field_simp
  obtain ⟨g,hg,hfit⟩ := ht.half (show 0 < η/n by positivity) hθ.le
    hs hρ hc (by rw [add_mul,hz,← two_mul]; exact heθ) (by rw [hz]; exact he)
  exact ⟨g,hg,ht.improve hg hfit⟩

#print axioms Test.fit
end AxisFit.Axis
