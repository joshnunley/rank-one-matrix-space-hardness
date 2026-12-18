import SliceBudget
open Finset WeightedTables Shortening TableCode AxisFit Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T A D : Type} [Field T] [Fintype T] {p cap r w h l m : ℕ} {μ : ℝ}

/-- Row j stores a list of m univariate coefficient polynomials for
the coordinate being fixed. The other free direction, if present,
is packed into the row index. -/
structure Digits (ok : A → Prop) (φ : T → A → D) (r m w h : ℕ) where
  digit : A → ℕ → ℕ → T[X]
  degree : ∀ a, ok a → ∀ j < r, ∀ i < m, (digit a j i).natDegree < w
  unique : ∀ a, ok a → ∀ b, ok b →
    (∀ j < r, ∀ i < m, digit a j i = digit b j i) → a = b
  evaluate : ∀ a, ok a → ∀ b, ok b → ∀ t, φ t a = φ t b → ∀ j < r,
    Jet.substAt ((X-C t)^h) m (digit a j) = Jet.substAt ((X-C t)^h) m (digit b j)

structure EvalRoom (T : Type) [Fintype T] (p cap r m w h l : ℕ) (μ : ℝ) : Prop where
  pos : 0 < r
  degree : r*w ≤ p
  depth : h < p
  width : l < p
  space : cap * Fintype.card T < (l+1)^(h+1)
  small : Jet.bound (r*w) h l < Fintype.card T
  ratio : 2 * (m * (Jet.bound (r*w) h l : ℝ)) ≤ μ * Fintype.card T

theorem Digits.limited [CharP T p] {ok : A → Prop} {φ : T → A → D}
    (d : Digits ok φ r m w h) (hr : EvalRoom T p cap r m w h l μ) :
    Limited ok φ cap μ := by
  intro S hs hv
  have hc := Jet.coordinate_collisions (S:=S) φ d.digit hr.pos hr.degree hr.depth hr.width
    (fun a ha => d.degree _ (hv _ ha)) ((Nat.mul_le_mul_right _ hs).trans_lt hr.space)
    hr.small (fun a ha b hb => d.unique a (hv _ ha) b (hv _ hb))
    (fun a ha b hb => d.evaluate a (hv _ ha) b (hv _ hb))
  rw [Fintype.expect_eq_sum_div_card]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  calc
    _ ≤ 2 * (S.card * (m * (Jet.bound (r*w) h l : ℝ))) := by exact_mod_cast hc
    _ = S.card * (2 * (m * (Jet.bound (r*w) h l : ℝ))) := by ring
    _ ≤ S.card * (μ * Fintype.card T) :=
      mul_le_mul_of_nonneg_left hr.ratio (Nat.cast_nonneg _)
    _ = _ := by ring

namespace SliceSpec
variable {K U I J : Type} [Field K] {C : ClauseSet U} {n B s : ℕ}
    {R : Reader K C n s B} {v : T → K} {H : Checks I A J D} (S : SliceSpec R v H)

/-- Lines can use the same row count as planes by adding zero rows. -/
structure Encoding (S : SliceSpec R v H) (r m w h : ℕ) where
  lineDigits : ∀ i < n, ∀ x, Digits (H.allowed (S.ln i x)) (S.toPt i) r m w h
  planeDigits : ∀ i < n, ∀ j < n, i ≠ j → ∀ x,
    Digits (H.allowed (S.pl i j x)) (S.toLn i j) r m w h

theorem sparse [CharP T p] (d : S.Encoding r m w h)
    (hr : EvalRoom T p cap r m w h l μ) : S.SparseSlices cap μ :=
  ⟨fun i hi x => (d.lineDigits i hi x).limited hr,
    fun i hi j hj hn x => (d.planeDigits i hi j hj hn x).limited hr⟩

end SliceSpec
end Transport
#print axioms Transport.Digits.limited
#print axioms Transport.SliceSpec.sparse
