import UEntry

/- End-to-end deterministic reduction. The program and polynomial budget
   are chosen before the number of variables and all the clause bits. -/
namespace HardRank
open Outer.Parameters
noncomputable section

theorem start (a : ℕ) : AtStart a := by
  intro u b p q _ _ H
  let d := fun z => depth a (b z)
  let r := fun z => residue (p z)
  let s := fun z => residue (q z)
  have hg : Start.Grid inputs r (fun z => 3*b z) := by
    refine ⟨prime_ops H.first,(inputs.lit 3).mul H.base,?_⟩
    exact H.first.powOfBound ((inputs.lit 3).mul H.base)
      (H.bound.size.le fun z => Nat.pow_le_pow_right (H.good z).first.pos
        (Nat.mul_le_mul_right _ (by omega)))
  have ht : Start.Shape inputs r b d :=
    ⟨hg,H.base,(inputs.lit 6).mul (((inputs.lit a).mul H.base).inc)⟩
  have hb (z : Instance) : 0 < b z := Nat.lt_of_lt_of_le (by decide) (H.good z).basic.1
  have hr (z : Instance) : b z ≤ (r z).card := (H.good z).basic.2.1.le
  have he (z : Instance) : (r z).card ≤ (s z).card := (H.good z).basic.2.2.1.le
  let E := fun z => Start.address (r z) (hb z) (hr z) (H.fits z)
  have hc : Start.Book inputs r b d id E := Start.book ht inputs.arg hb hr H.fits
  have hk := Start.visible hc (prime_ops H.second) he
  refine ⟨_,hk.readable,?_⟩
  intro z
  have h := H.good z
  obtain ⟨h1,h2⟩ := h.large.b_sizes h.base_eq
  have rd := prepare (ZMod (p z)) (ZMod.card (p z)) h1 h2 h.p_lo h.p_hi
  exact Start.seed (E z) (Start.clauses z) (r z)
    (Start.embed (r z) (s z) (he z)) (Start.decode (r z) (s z))
    (Start.cancel (r z) (s z) (he z)) (ZMod.card (p z)) rd

theorem original : Original := main_of_start (fun a _ => start a)

/-- For each fixed finite output field, symbol encoding and exponent, one
    program maps signed 3-clause incidence arrays to independent bases.
    Work is bounded by a polynomial in the input bit length. The gap
    concerns all nonzero matrices in the span and uses the printed side N. -/
theorem rank_one_gap (F : Type) [Field F] [Finite F]
    (w : ℕ) (enc : F ↪ (Fin w → Bool)) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ (prog : Prog) (time : Budget), ∀ z : Instance,
      (prog.run (source z)).2 ≤ time.eval (source z).bits.length ∧
      ∃ (N d : ℕ) (B : Fin d → Matrix (Fin N) (Fin N) F),
        (prog.run (source z)).1 = dense enc B ∧
        1 < N ∧ 0 < d ∧ LinearIndependent F B ∧
        let L := Submodule.span F (Set.range B)
        (∃ Y ∈ L, Y ≠ 0) ∧
        (Sat z ↔ ∃ Y ∈ L, Y.rank = 1) ∧
        (¬Sat z → ∀ Y ∈ L, Y ≠ 0 → (N:ℝ)^(1-ε) < (Y.rank:ℝ)) :=
  original F w enc ε hε hε'

end
end HardRank
#print axioms HardRank.start
#print axioms HardRank.original
#print axioms HardRank.rank_one_gap
