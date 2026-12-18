import SliceDecode
open Finset AxisFit Shortening TableCode DistanceRank Filter
open scoped Classical BigOperators
noncomputable section
namespace Transport

structure Replacement {I A J B U V W D : Type} (C : Checks I A J B) (H : Checks U V W D)
    (len cap : ℕ) (μ : ℝ) : Prop where
  wired : Wired C H len cap μ
  extend : ∀ x, Consistent H x → ∃ y, Consistent C y

theorem through_rounds {Is As Js Bs : ℕ → Type}
    (H : ∀ j, Checks (Is j) (As j) (Js j) (Bs j))
    {r len cap : ℕ} {μ : ℝ} (hw : ∀ j < r, Replacement (H j) (H (j+1)) len cap μ)
    (h : ∃ x, Consistent (H r) x) : ∃ y, Consistent (H 0) y := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨x,hx⟩ := h
    exact ih (fun j hj => hw j (by omega)) ((hw r (by omega)).extend x hx)

/-- The matrix space is chosen before any satisfiability witness.
All soundness inputs are descriptions of single labels, local
comparisons, actual round layouts and numerical inequalities. -/
theorem rank_from_slices (F : Type) [Field F] [Finite F]
    {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∀ᶠ m : ℕ in atTop,
      ∀ {Is As Js Bs : ℕ → Type} [∀ j, Fintype (Is j)] [∀ j, Fintype (As j)]
        [∀ j, Fintype (Bs j)] [Nonempty (Is 0)]
        (H : ∀ j, Checks (Is j) (As j) (Js j) (Bs j))
        (e : Is 0 × As 0 ≃ Fin m),
      ∃ L : Submodule F (Square F m),
      Transfers (code F e (H 0)) (Fintype.card (Is 0))
        (Nat.clog (Nat.card F) (m*m+1)) L ∧
      ∀ {T K U : Type} [Fintype T] [Field T] [Field K]
        {p : ℕ} [CharP T p] {b s : ℕ} {C : ClauseSet U} (R : Reader K C (3*b) s (2*b))
        {v : T → K} (_hv : Function.Injective v) (r cap len N rows digits w h l : ℕ)
        (μ β ν : ℝ) (S : SliceSpec R v (H r)),
        0 ≤ μ → μ * (2*cost len)^r ≤ β →
        (Fintype.card (Is 0) : ℝ) * (m : ℝ)^(1-ε/2) ≤ cap →
        3 ≤ b → b^48 < Fintype.card T →
        0 ≤ ν → (N+1:ℝ)*β ≤ 1/2 → (b:ℝ)^20*(ν+(2*N+1:ℝ)*β) ≤ 1 →
        EvalRoom T p cap rows digits w h l ν → S.Encoding rows digits w h →
        Bounded (H r) N →
        ((∃ x, Satisfies C x) → ∃ a, Consistent (H r) a) →
        (∀ j < r, Replacement (H j) (H (j+1)) len cap μ) →
        ((∃ x, Satisfies C x) → ∃ X ∈ L, X.rank = 1) ∧
        ((¬ ∃ x, Satisfies C x) → ∀ X ∈ L, X ≠ 0 → (m : ℝ)^(1-ε) < (X.rank : ℝ)) := by
  filter_upwards [rank_from_routes F he hu] with m hm
  intro Is As Js Bs ii aa bb hh H e
  obtain ⟨L,hL,h⟩ := hm H e
  refine ⟨L,hL,?_⟩
  intro T K U ti tf kf p cp b s C R v hv r cap len N rows digits w depth l μ β ν S
    hμ hs hc hb hq hν ht he' hr d check hf hw
  have h0 : 0 ≤ cost len := by unfold cost; positivity
  have hβ : 0 ≤ β := le_trans (by positivity) hs
  exact h R hv r cap len μ β (target b) hμ hs hc (by omega) (fitting_size hb hq)
    le_rfl (fun hx => through_rounds H hw (hf hx)) (fun j hj => (hw j hj).wired)
    (S.extracts F d hb hr check hν hβ ht he')

end Transport
#print axioms Transport.rank_from_slices
