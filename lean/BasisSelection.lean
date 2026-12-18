import Violation
open Polynomial Finset Module DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Penalty
variable {E F : Type} [Field E] [Field F] {n m r : ℕ}

open Matrix AxisFit Routing
variable {s : ℕ}

abbrev Options (F : Type) (n : ℕ) := Fin n × Fin n → Bool → Square F (3*n)

def chooseBasis (D : Fin n → Routing.Flag (Fin s)) (U : Options F n) (C : ClauseSet (Fin s))
    (ij : Fin n × Fin n) :=
  U ij (decide (Flag.live C (D ij.2)))

def list (B : Pair F n →ₗ[F] Square F (2*n)) (A : Square F n →ₗ[F] Square F n) :
    Options F n := fun ij b =>
  let X : Square F n := Matrix.single ij.1 ij.2 1
  block X (B (A X,if b then 0 else X))

theorem choose_eq (D : Fin n → Routing.Flag (Fin s)) (C : ClauseSet (Fin s))
    (B : Pair F n →ₗ[F] Square F (2*n)) (A : Square F n →ₗ[F] Square F n) :
    chooseBasis D (list B A) C =
    (display (penalty B A (fun i => Flag.live C (D i)))) ∘ (Matrix.stdBasis F (Fin n) (Fin n)) := by
  funext ij
  rcases ij with ⟨i,j⟩
  have h := on_unit (F:=F) (fun i => Flag.live C (D i)) i j
  rw [Function.comp_apply,Matrix.stdBasis_eq_single]
  let X : Square F n := Matrix.single i j 1
  change block X (B (A X,if decide (Flag.live C (D j)) then 0 else X)) =
    block X (B (A X,removed F (fun i => Flag.live C (D i)) X))
  simp only [X,h,decide_eq_true_eq]

theorem span_display (f : Square F n →ₗ[F] Square F (2*n)) :
    Submodule.span F (Set.range ((display f) ∘ Matrix.stdBasis F (Fin n) (Fin n))) =
      LinearMap.range (display f) := by
  rw [Set.range_comp,← Submodule.map_span,Module.Basis.span_eq,Submodule.map_top]

def Direct (D : Fin n → Routing.Flag (Fin s)) (ε : ℝ) :=
  ∀ (F : Type) [Field F] [Finite F], ∃ U : Options F n,
    (∀ (ij : Fin n × Fin n) b i j, U ij b (row n i) (row n j) =
      Matrix.single ij.1 ij.2 (1:F) i j) ∧
    ∀ C : ClauseSet (Fin s),
      LinearIndependent F (chooseBasis D U C) ∧
      Separates (Submodule.span F (Set.range (chooseBasis D U C))) ε (∃ x, Satisfies C x)

theorem direct_of_solves {D : Fin n → Routing.Flag (Fin s)} {ε δ : ℝ}
    (h : Solves D δ) (hn : 0 < n)
    (hl : ((3*n:ℕ):ℝ)^(1-ε) ≤ (n:ℝ)^(1-δ))
    (hh : ((3*n:ℕ):ℝ)^(1-ε) < n) :
    Direct D ε := by
  intro F f hf
  obtain ⟨L,hL⟩ := h F
  obtain ⟨A,hA⟩ := Shortening.project_out L
  obtain ⟨B,hB⟩ := rank_code F hn
  refine ⟨list B A,fun ij b i j => top _ _ i j,?_⟩
  intro C
  rw [choose_eq,span_display]
  exact ⟨(Matrix.stdBasis F _ _).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr (systematic _)),basis_gap B A _ hA hB (hL C) hl hh⟩

end Outer.Penalty
#print axioms Outer.Penalty.choose_eq
#print axioms Outer.Penalty.direct_of_solves
