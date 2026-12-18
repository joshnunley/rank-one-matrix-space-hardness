import OuterStage
open AxisFit Transport Shortening TableCode Polynomial Module CrossField
open scoped Classical
noncomputable section
namespace Outer
def rowCount (b : ℕ) := arity (3*b)*(degree b+1)
def scale (b : ℕ) := 3*b*b

structure Ready (T : Type) [Fintype T] (b h p l cap : ℕ) (ν β : ℝ) : Prop where
  base : 0 < b
  depth : 0 < h
  letters : b ≤ Fintype.card T
  large : 4*digitsWidth b h < Fintype.card T
  interp : degree b+1 ≤ Fintype.card T
  fit : 128*(3*b)*(degree b+1)^2 ≤ Fintype.card T
  room : EvalRoom T p cap (rowCount b) (degree b+1) (digitsWidth b h) h l ν
  nonneg : 0 ≤ ν
  error : 0 ≤ β
  small : (checksPerSite b h (Fintype.card T)+1:ℝ)*β ≤ 1/2
  tiny : (scale b:ℝ)^20*(ν+(2*checksPerSite b h (Fintype.card T)+1:ℝ)*β) ≤ 1

variable {T Q I : Type} [Field T] [Field Q] [Fintype T] [Fintype I] [Fintype Q]
    {b h p l cap : ℕ} [CharP T p] {ν β : ℝ}

/-- The actual outer program is fixed before asking either question.
Its soundness holds for table coefficients in any field. -/
theorem compile (Q : Type) [Field Q] [Fintype Q] (C : ClauseSet I)
    (hi : Fintype.card I ≤ b^b) (hq : Fintype.card T ≤ Fintype.card Q)
    (a : Ready T b h p l cap ν β) :
    ∃ H : Stage Q,
      H.width = initial b h (Fintype.card T) ∧ (Fintype.card T)^(3*b) ≤ H.tables ∧
      H.count ≤ gross b h (Fintype.card T) ∧
      ((∃ x, Satisfies C x) → ∃ y, Consistent H.checks y) ∧
      ∀ (F : Type) [Field F], ∀ M : ℕ, 0 < M → M ≤ cap →
        Within F H.checks M (β*M) → ∃ x, Satisfies C x := by
  obtain ⟨E⟩ := address_exists a.letters hi
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hq
  let W := E.build C a.large e
  obtain ⟨hw,ht,hc,hb⟩ := E.numbers C a.large e
  refine ⟨W.stage,hw,ht,hc,E.admits C a.large e a.base a.depth a.interp,?_⟩
  intro F f
  let φ := algebraMap T[X] (RatFunc T)
  have hφ : Function.Injective φ := RatFunc.algebraMap_injective _
  have hs : b ≤ scale b := by unfold scale; nlinarith [Nat.le_mul_self b]
  have ha : 3 ≤ scale b := by unfold scale; nlinarith [a.base,Nat.le_mul_self b]
  have hv := hφ.comp (node_inj a.depth)
  have h1 : 0 < 3*b := Nat.mul_pos (by decide) a.base
  have h2 : degree b ≤ 2*scale b := by unfold degree scale; exact le_of_eq (by ring)
  have wt : AtSite (E.system C h a.large).checks W.stage.checks := W.transfer
  have k := wt.extracts F (E.spec C a.base a.large φ hφ)
    (E.enc C a.base a.large φ hφ) ha h1 (by omega) h2 a.room hb a.nonneg a.error a.small a.tiny
  have hdec := decode_tables (R:=E.reader C (φ.comp Polynomial.C) a.base)
    (H:=W.stage.checks) (F:=F) hv h1 a.fit le_rfl k
  exact hdec

end Outer
#print axioms Outer.compile
