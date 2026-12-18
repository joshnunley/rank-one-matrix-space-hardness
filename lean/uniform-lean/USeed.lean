import USeedFrame
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section

open Outer.Parameters Polynomial
variable {T Q I : Type} [Field T] [Field Q] [Fintype T] [Fintype I] [Fintype Q]
    {a b p : ℕ} (E : Address T I b) (C : ClauseSet I)
    (r : Numbering T) (e : T ↪ Q) (g : Q → T) (eg : Function.LeftInverse g e)

theorem numbers (h : ℕ) (hc : Fintype.card T = p) :
    let W := frame E C r e g eg h
    W.deck.d = initial b h p ∧ p^(3*b) ≤ W.deck.S.tables ∧
    W.deck.S.count ≤ gross b h p ∧ Bounded W.deck.S.checks (checksPerSite b h p) := by
  intro W
  have h1 : W.tests.card = tests b h p := by
    change Outer.size b h + 11*r.card = _
    rw [r.card_eq,hc]; rfl
  have h2 : W.cells.card = initial b h p := by
    rw [W.cells_card,h1]
    have he : W.views.card = 2*p+1 := by
      change 1 + 2*r.card = 2*p+1
      rw [r.card_eq,hc,add_comm]
    rw [he]; rfl
  have ht := table_count (T:=T) (n:=3*b)
  rw [hc] at ht
  have hw : W.sites.card = Fintype.card (Site T (3*b)) := (sites r (3*b)).card_eq
  have hj : W.edges.card = (3*b)*(3*b)*p^(3*b) := by
    change (3*b)*(3*b)*r.card^(3*b) = _
    rw [r.card_eq,hc]
  refine ⟨h2,ht.1,?_,?_⟩
  · rw [W.count,hw,hj,h1,h2]
    let R := p^(3*b)
    let S := (3*b)*(3*b)+1
    let N := checksPerSite b h p
    change Fintype.card (Site T (3*b)) + (3*b)*(3*b)*R +
      Fintype.card (Site T (3*b))*N ≤ S*(2+N)*R
    calc
      _ ≤ S*R + S*R + S*R*N := Nat.add_le_add
        (Nat.add_le_add ht.2 (Nat.mul_le_mul_right _ (Nat.le_succ _))) (Nat.mul_le_mul_right _ ht.2)
      _ = _ := by ring
  · have hb := W.bounded
    rw [h2,h1] at hb
    exact hb

theorem seed [CharP T p] (hc : Fintype.card T = p)
    (rd : Ready T b (depth a b) p (b^40) (budget a b p) (rate b) (tolerance p)) :
    Seed (frame E C r e g eg (depth a b)).deck a b p (∃ x, Satisfies C x) := by
  let W := frame E C r e g eg (depth a b)
  obtain ⟨hw,ht,hn,hb⟩ := numbers E C r e g eg (depth a b) hc
  have wt := transfer E C r e g eg rd.depth rd.interp rd.large
  refine ⟨hw,ht,hn,?_,?_⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w⟩ := E.witness C rd.base hx
    exact ⟨_,wt.consistent _ (w.consistent rd.depth rd.interp rd.large)⟩
  intro F f
  let φ := algebraMap T[X] (RatFunc T)
  have hφ : Function.Injective φ := RatFunc.algebraMap_injective _
  have hs : b ≤ scale b := by unfold scale; nlinarith [Nat.le_mul_self b]
  have ha : 3 ≤ scale b := by unfold scale; nlinarith [rd.base,Nat.le_mul_self b]
  have hv := hφ.comp (node_inj rd.depth)
  have h1 : 0 < 3*b := Nat.mul_pos (by decide) rd.base
  have h2 : Outer.degree b ≤ 2*scale b := by unfold Outer.degree scale; exact le_of_eq (by ring)
  rw [← hc] at hb
  have k := wt.extracts F (E.spec C rd.base rd.large φ hφ)
    (E.enc C rd.base rd.large φ hφ) ha h1 (by omega) h2 rd.room hb rd.nonneg rd.error rd.small rd.tiny
  exact decode_tables (R:=E.reader C (φ.comp Polynomial.C) rd.base)
    (H:=W.deck.S.checks) (F:=F) hv h1 rd.fit le_rfl k

end
end HardRank.Start

#print axioms HardRank.Start.seed
