import BasisSelection
open Polynomial Finset Module DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Penalty
variable {E F : Type} [Field E] [Field F] {n m r : ℕ}

open Routing AxisFit

theorem absorb {a s p : ℕ} {ε : ℝ} (he : 0 < ε) (hu : ε < 1) (ha : 1 ≤ a)
    (hx : 40 ≤ (a:ℝ)*(ε/2/2)) (hp : 2 ≤ p) (hn : p^a ≤ n) :
    ((3*side n s p:ℕ):ℝ)^(1-ε) ≤ (side n s p:ℝ)^(1-ε/2) ∧
    ((3*side n s p:ℕ):ℝ)^(1-ε) < side n s p := by
  have h1 : p ≤ n := (Nat.le_self_pow (by omega) _).trans hn
  have hm : n ≤ side n s p := Nat.le_mul_of_pos_right _ (by omega)
  have hk : (3*side n s p)^a ≤ side n s p^(a+6) := by
    have hh : 3^a ≤ side n s p^6 := by
      have hg : 3 ≤ p^2 := by nlinarith
      calc
        _ ≤ (p^2)^a := Nat.pow_le_pow_left hg _
        _ = (p^a)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _ ≤ side n s p^2 := Nat.pow_le_pow_left (hn.trans hm) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    rw [mul_pow,pow_add,mul_comm (3^a)]
    exact Nat.mul_le_mul_left _ hh
  have hh := preserve hu ha (by linarith only [hx]) (by omega) hk
  exact ⟨hh,hh.trans_lt (Real.rpow_lt_self_of_one_lt (by exact_mod_cast
    (show 1 < side n s p by omega)) (by linarith))⟩

/-- For every variable count, a fixed polynomial-size menu of pairs
of basis matrices suffices. Each choice reads at most one bit of the
clause incidence vector. There are exactly n² independent generators
on side 3n, including in the unsatisfiable case. -/
theorem direct_basis {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ m : ℕ, s ≤ m ∧ 3*m ≤ (K+s)^d ∧
      ∃ D : Fin m → Routing.Flag (Fin s), Direct D ε := by
  obtain ⟨a,K,d,ha,hx,h⟩ := with_slack (show 0 < ε/2/2 by linarith) (by linarith)
  refine ⟨K+3,(a+1)*d*7+1,?_⟩
  intro s
  obtain ⟨n,p,t,hp,hs,hn,hp',ht,ht',R,hR⟩ := h s
  obtain ⟨hl,hb,hside⟩ := padding ha hp.out.two_le hs hp'
  have he' := preserve (show ε/2 < 1 by linarith) ha hx (show 1 ≤ n by omega) hside
  let σ : Fin (s^3) ≃ (Fin 3 → Fin s) := Fintype.equivOfCardEq (by simp)
  let e : Fin (side n s p) ≃ Routing.Address (ZMod p) (s^3) n :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      simp only [Routing.Address,Port,Fintype.card_fin,Fintype.card_prod,Fintype.card_option,
        Fintype.card_bool,ZMod.card,side])
  have hsolve : Solves (flag R σ e) (ε/2) := by
    intro F f hf
    obtain ⟨_,_,hL⟩ := hR F
    obtain ⟨L,hg⟩ := hL hf
    exact ⟨wide R σ e L,fun C => literal_gap R σ e C _ L (hg C) he'⟩
  obtain ⟨h1,h2⟩ := absorb (s:=s) he hu ha hx hp.out.two_le hp'
  refine ⟨side n s p,hl,?_,flag R σ e,direct_of_solves hsolve ?_ h1 h2⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul (by omega) ((polynomial ha hn hb).trans (Nat.pow_le_pow_left (by omega) _))
  unfold side
  have hn0 : 0 < n := by omega
  positivity

end Outer.Penalty
#print axioms Outer.Penalty.direct_basis
