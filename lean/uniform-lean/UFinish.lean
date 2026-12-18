import UDeck
import UScale
import ScaleDegree

namespace HardRank
open Outer.Parameters Shortening
noncomputable section

variable {K : Instance → Type} [∀ z, Field (K z)] {r : (z : Instance) → Numbering (K z)}
    {D : (z : Instance) → Deck (K z)} {a : ℕ} {b p q u : Instance → ℕ} {ε : ℝ}

/-- End-to-end link from a readable final stage to an explicitly written
    parity-check matrix. Includes the exponent and extension losses. -/
theorem distance_of_deck (F : Type) [Field F] [Finite F]
    (he : 0 < ε) (hu : ε < 1) (ha : 40 ≤ (a:ℝ)*ε)
    (scale : ∀ z, Scale a (b z) (p z) (q z) (u z))
    (hb : Small inputs.size (fun z => p z ^ ((a+14)*b z)))
    (hs : ∀ z, Sized (D z).S a (b z) (p z) (Sat z))
    (hr : NatCan inputs (fun z => (r z).card)) (h : Readable inputs r D) :
    DistanceSource F ε := by
  let N (z : Instance) := Entries (D z).S
  have ht : ∀ z, 0 < (D z).sites.card := by
    intro z; rw [Deck.site_count]; exact Fintype.card_pos
  have hnt : ∀ z, (D z).sites.card ≤ N z := by
    intro z
    unfold N
    rw [← (D z).total (r z)]
    exact Nat.le_mul_of_pos_right _ (Numbering.pos _)
  have hlow (z : Instance) : p z ^ (3*b z) ≤ N z := by
    have hh := hnt z
    rw [Deck.site_count] at hh
    exact (hs z).lower.trans hh
  have hbig (z : Instance) : 1 < N z := by
    have := (scale z).basic.1
    exact (Nat.one_lt_pow (by omega) (scale z).first.one_lt).trans_le (hlow z)
  have hsmall : Small inputs.size (fun z => (r z).card ^ (D z).d) := by
    apply hb.le
    intro z
    apply Nat.le_trans _ (hs z).length
    rw [← (D z).total (r z)]
    exact Nat.le_mul_of_pos_left _ (ht z)
  have hc := h.final hr hsmall
  have hnp : ∀ z, 1 < (Fibers.cols (D z).sites ((D z).labels (r z))).card := fun z =>
    (hbig z).trans_eq ((D z).total _).symm
  obtain ⟨H,hH,hh⟩ := hc.checks F h.ni ht hnp
  refine ⟨H,hH,?_⟩
  intro z
  have hdeg := (scale z).loss_absorbed he ha (hlow z) (hs z).length (Nat.card F)
    Finite.one_lt_card
  let e := ((D z).sites.prod ((D z).labels (r z))).ix
  have hN : (Fibers.cols (D z).sites ((D z).labels (r z))).card = N z := (D z).total _
  have hp : 100 ≤ p z := (scale z).basic.1.trans (scale z).basic.2.1.le
  have cap := cap_exponent hu ha hp ((D z).S.tables_le.trans (hs z).count)
    (n:=(Fibers.cols (D z).sites ((D z).labels (r z))).card) (hN.trans_le (hs z).length)
  rw [hh]
  constructor
  · change 2*(Nat.clog (Nat.card F) (_*_+1):ℝ) ≤ (_:ℝ)^(ε/2)
    simpa only [← hN] using hdeg
  · simp only [Fibers.kernel,Deck.site_count]
    exact (hs z).works F _ e _ cap

/-- The exact search from s^a already supplies every needed size bound. -/
theorem explicit_of_deck (F : Type) [Field F] [Finite F] {w : ℕ} (enc : F ↪ (Fin w → Bool))
    (he : 0 < ε) (hu : ε < 1) (ha : 1 ≤ a) (ha' : 40 ≤ (a:ℝ)*ε)
    (hs : ∀ z, let u := index a (z.vars^a)
              Sized (D z).S a (base u) (primes u).1 (Sat z))
    (hr : NatCan inputs (fun z => (r z).card)) (h : Readable inputs r D) :
    Explicit enc ε := by
  let u (z : Instance) := index a (z.vars^a)
  let q (z : Instance) := (primes (u z)).2
  have hv : NatCan inputs Instance.vars := inputs.arg.left
  obtain ⟨_,_,_,_,_,_,hb⟩ := scales_can (hv.pow a) ha
  exact of_distance enc he hu
    (distance_of_deck F (a:=a) (q:=q) (u:=u) he hu ha'
      (fun z => (search ha (z.vars^a)).1) hb.size hs hr h)

end
end HardRank
#print axioms HardRank.explicit_of_deck
