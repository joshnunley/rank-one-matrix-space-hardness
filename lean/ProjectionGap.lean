import MaskSize
open Finset Matrix AxisFit DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Routing
variable {T F I : Type} [Field T] [Field F] {l n m : ℕ}

def Solves {s : ℕ} (D : Fin m → Flag (Fin s)) (ε : ℝ) :=
  ∀ (F : Type) [Field F] [Finite F], ∃ L : Submodule F (Square F m), ∀ C : ClauseSet (Fin s),
    Separates (columns L (fun j => Flag.live C (D j))) ε (∃ x, Satisfies C x)

/-- The field and the clauses are unknown when the bit positions
are chosen. Clause bits control individual columns of one fixed
space per input length and coefficient field. -/
theorem projections {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ m : ℕ, s ≤ m ∧ m ≤ (K+s)^d ∧
      ∃ D : Fin m → Flag (Fin s), Solves D ε := by
  obtain ⟨a,K,d,ha,hx,h⟩ := with_slack (show 0 < ε/2 by linarith) (by linarith)
  refine ⟨K+2,(a+1)*d*7,?_⟩
  intro s
  obtain ⟨n,p,t,hp,hs,hn,hp',ht,ht',R,hR⟩ := h s
  obtain ⟨hl,hb,hside⟩ := padding ha hp.out.two_le hs hp'
  have he' := preserve hu ha hx (show 1 ≤ n by omega) hside
  let σ : Fin (s^3) ≃ (Fin 3 → Fin s) :=
    Fintype.equivOfCardEq (by simp)
  let e : Fin (side n s p) ≃ Address (ZMod p) (s^3) n :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      simp only [Address,Port,Fintype.card_fin,Fintype.card_prod,Fintype.card_option,
        Fintype.card_bool,ZMod.card,side])
  refine ⟨side n s p,hl,polynomial ha hn hb,flag R σ e,?_⟩
  intro F f hf
  obtain ⟨_,_,hL⟩ := hR F
  obtain ⟨L,hg⟩ := hL hf
  exact ⟨wide R σ e L,fun C => literal_gap R σ e C _ L (hg C) he'⟩

end Outer.Routing
#print axioms Outer.Routing.projections
