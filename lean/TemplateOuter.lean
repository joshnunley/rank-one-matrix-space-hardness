import TemplateRecode
open AxisFit Transport Shortening TableCode Polynomial Module CrossField
open scoped Classical
noncomputable section
namespace Outer
variable {T Q I : Type} [Field T] [Field Q] [Fintype T] [Fintype I] [Fintype Q]
    {b h p l cap : ℕ} [CharP T p] {ν β : ℝ}

theorem common_outer (Q : Type) [Field Q] [Fintype Q]
    (hi : Fintype.card I ≤ b^b) (hq : Fintype.card T ≤ Fintype.card Q)
    (a : Ready T b h p l cap ν β) :
    ∃ H : Template T I Q,
      H.shape.width = initial b h (Fintype.card T) ∧ (Fintype.card T)^(3*b) ≤ H.shape.tables ∧
      H.shape.count ≤ gross b h (Fintype.card T) ∧ ∀ C : ClauseSet I,
      ((∃ x, Satisfies C x) → ∃ y, Consistent (H.stage C).checks y) ∧
      ∀ (F : Type) [Field F], ∀ M : ℕ, 0 < M → M ≤ cap →
        Within F (H.stage C).checks M (β*M) → ∃ x, Satisfies C x := by
  obtain ⟨E⟩ := address_exists a.letters hi
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hq
  let W := E.build (blank I) a.large e
  obtain ⟨hw,ht,hc,_⟩ := E.numbers (blank I) a.large e
  choose ρ hρ using E.shared_rules h a.large
  let H := W.template ρ
  refine ⟨H,hw,ht,hc,?_⟩
  intro C
  let wt : AtSite (E.system C h a.large).checks (H.stage C).checks := {
    input := W.pack ρ
    output := W.exportValue
    left := rfl
    right := rfl
    allowed := by
      intro i y
      refine (W.common ρ i C y).trans ?_
      apply exists_congr
      intro z
      exact and_congr ((hρ i C z).symm.trans ((E.system C h a.large).passing i z).symm) Iff.rfl
    lhs := fun j z _ => W.packed ρ j false z
    rhs := fun j z _ => W.packed ρ j true z }
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨D⟩ := E.witness C a.base hx
    exact ⟨_,wt.consistent _ (D.consistent a.depth a.interp a.large)⟩
  have hb : Bounded (H.stage C).checks (checksPerSite b h (Fintype.card T)) := by
    have h0 := W.bound ρ C
    rw [show Fintype.card (View T) = 2*Fintype.card T+1 by simp [View]] at h0
    exact h0
  intro F f
  let φ := algebraMap T[X] (RatFunc T)
  have hφ : Function.Injective φ := RatFunc.algebraMap_injective _
  have hs : b ≤ scale b := by unfold scale; nlinarith [Nat.le_mul_self b]
  have ha : 3 ≤ scale b := by unfold scale; nlinarith [a.base,Nat.le_mul_self b]
  have hv := hφ.comp (node_inj a.depth)
  have h1 : 0 < 3*b := Nat.mul_pos (by decide) a.base
  have h2 : degree b ≤ 2*scale b := by unfold degree scale; exact le_of_eq (by ring)
  have k := wt.extracts F (E.spec C a.base a.large φ hφ)
    (E.enc C a.base a.large φ hφ) ha h1 (by omega) h2 a.room hb a.nonneg a.error a.small a.tiny
  have hdec := decode_tables (R:=E.reader C (φ.comp Polynomial.C) a.base)
    (H:=(H.stage C).checks) (F:=F) hv h1 a.fit le_rfl k
  exact hdec

end Outer
#print axioms Outer.common_outer
