import RouteDecode
open Finset AxisFit Shortening TableCode DistanceRank Filter
open scoped Classical BigOperators
noncomputable section
namespace Transport

theorem margin {T : Type} [Fintype T] [Nonempty T] {n B : ℕ} {δ : ℝ}
    (hn : 0 < n) (hq : 128*n*(B+1)^2 ≤ Fintype.card T)
    (he : δ ≤ 1/(64*(n:ℝ)*(B+1))) : Margin T n B δ := by
  have ht : δ ≤ 1/64 := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine he.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    nlinarith only [h1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) B)]
  have hr : (n:ℝ)*B/Fintype.card T ≤ 1/128 := by
    have h2 : 128*n*B ≤ Fintype.card T := by
      exact (Nat.mul_le_mul_left _ (by nlinarith : B ≤ (B+1)^2)).trans hq
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by norm_num)).mpr
    have ha := Nat.cast_le (α:=ℝ) |>.mpr h2
    simp only [Nat.cast_mul,Nat.cast_ofNat] at ha
    linarith
  refine ⟨hn,hq,he,?_,?_⟩ <;>
    simp only [Reader.fitCost,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv] at * <;>
    linarith only [ht,hr]

variable {F I A J B : Type} [Field F] [Fintype A] [Fintype B]
  {T K U : Type} [Fintype T] [Nonempty T] [Field K] {n s D : ℕ}
  {C : ClauseSet U}

/-- The interface still required from the outer constraint system.
The extraction covers all nonzero list sizes up to cap. -/
def Extracts (F : Type) [Field F] (H : Checks I A J B) (R : Reader K C n s D)
    (v : T → K) (cap : ℕ) (β δ : ℝ) : Prop :=
  ∀ M : ℕ, 0 < M → M ≤ cap → Within F H M (β*M) →
    ∃ (L : Cube T n → Type) (_fin : ∀ x, Fintype (L x)), Nonempty (Paths R v L δ)

theorem decode_tables {H : Checks I A J B} {R : Reader K C n s D}
    {v : T → K} (hv : Function.Injective v)
    {cap : ℕ} {β δ : ℝ} (hn : 0 < n) (hq : 128*n*(D+1)^2 ≤ Fintype.card T)
    (he : δ ≤ 1/(64*(n:ℝ)*(D+1))) (h : Extracts F H R v cap β δ)
    (M : ℕ) (hm : 0 < M) (hc : M ≤ cap) (ht : Within F H M (β*M)) :
    ∃ x, Satisfies C x := by
  obtain ⟨L,hl,⟨paths⟩⟩ := h M hm hc ht
  exact sound hv (margin hn hq he) paths

/-- Both backward implications from TableCode are now discharged
by structural witnesses and numerical bounds. Building those witnesses
for every formula and checking running time are separate obligations. -/
theorem rank_from_routes (F : Type) [Field F] [Finite F]
    {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∀ᶠ m : ℕ in atTop,
      ∀ {Is As Js Bs : ℕ → Type} [∀ j, Fintype (Is j)] [∀ j, Fintype (As j)]
        [∀ j, Fintype (Bs j)] [Nonempty (Is 0)]
        (H : ∀ j, Checks (Is j) (As j) (Js j) (Bs j))
        (e : Is 0 × As 0 ≃ Fin m),
      ∃ L : Submodule F (Square F m),
      Transfers (code F e (H 0)) (Fintype.card (Is 0))
        (Nat.clog (Nat.card F) (m*m+1)) L ∧
      ∀ {T K U : Type} [Fintype T] [Nonempty T] [Field K]
        {n s D : ℕ} {C : ClauseSet U} (R : Reader K C n s D)
        {v : T → K} (_hv : Function.Injective v) (r cap len : ℕ) (μ β δ : ℝ),
        0 ≤ μ → μ * (2*cost len)^r ≤ β →
        (Fintype.card (Is 0) : ℝ) * (m : ℝ)^(1-ε/2) ≤ cap →
        (0 < n) → 128*n*(D+1)^2 ≤ Fintype.card T →
        δ ≤ 1/(64*(n:ℝ)*(D+1)) →
        ((∃ x, Satisfies C x) → ∃ a, Consistent (H 0) a) →
        (∀ j < r, Wired (H j) (H (j+1)) len cap μ) →
        Extracts F (H r) R v cap β δ →
        ((∃ x, Satisfies C x) → ∃ X ∈ L, X.rank = 1) ∧
        ((¬ ∃ x, Satisfies C x) → ∀ X ∈ L, X ≠ 0 → (m : ℝ)^(1-ε) < (X.rank : ℝ)) := by
  filter_upwards [rank_from_tables F he hu] with m hm
  intro Is As Js Bs ii aa bb hh H e
  obtain ⟨L,hL,h⟩ := hm H e
  refine ⟨L,hL,?_⟩
  intro T K U ti tn kf n s D C R v hv r cap len μ β δ hμ hs hc hn hq hd hf hw hx
  have hp : 1 ≤ cost len := by unfold cost; linarith [Nat.cast_nonneg (α:=ℝ) len]
  exact h _ r cap (cost len) μ β hp hμ hs hc hf (step H F hμ hw)
    (decode_tables hv hn hq hd hx)

end Transport

#print axioms Transport.decode_tables
#print axioms Transport.rank_from_routes
