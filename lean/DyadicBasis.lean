import RoundSide
open Polynomial Finset Module DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Penalty
open Routing AxisFit

theorem dyadic_lift {s a p n : ℕ} {ε : ℝ} {D : Fin n → Routing.Flag (Fin s)}
    (he : 0 < ε) (hu : ε < 1) (ha : 1 ≤ a) (hx : 40 ≤ (a:ℝ)*(ε/2/2/2))
    (hp : 2 ≤ p) (hn : p^a ≤ n) (hs : Solves D (ε/2/2)) :
    ∃ j, n ≤ 2^j ∧ 2^j ≤ 2*n ∧ ∃ D' : Fin (2^j) → Routing.Flag (Fin s), Direct D' ε := by
  have h1 : p ≤ n := (Nat.le_self_pow (by omega) _).trans hn
  let j := Nat.clog 2 n
  obtain ⟨hl,hh⟩ := round_power (show 1 < n by omega)
  obtain ⟨π,σ,hπ⟩ := repeat_indices (by omega : 0 < n) hl
  refine ⟨j,hl,hh,D ∘ π,?_⟩
  have hpow : (2^j)^a ≤ n^(a+6) := by
    calc
      _ ≤ (2*n)^a := Nat.pow_le_pow_left hh _
      _ = n^a*2^a := by rw [mul_pow,mul_comm]
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (((Nat.pow_le_pow_left hp _).trans hn).trans
          (Nat.le_self_pow (by decide) _))
  have hx' := preserve (show ε/2 < 1 by linarith) ha (show 40 ≤ (a:ℝ)*(ε/2/2)
    by linarith only [hx]) (by omega) hpow
  have hm := absorb (s:=0) he hu ha (by linarith only [hx]) hp (hn.trans hl)
  simp only [side,zero_pow (by decide : 3 ≠ 0),zero_mul,zero_add,mul_one] at hm
  exact direct_of_solves (repeat_solve hπ hs hx') (by positivity) hm.1 hm.2

/-- The field degree required for the penalty is a power of two. -/
theorem dyadic_basis {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ j : ℕ, s ≤ 2^j ∧ 3*2^j ≤ (K+s)^d ∧
      ∃ D : Fin (2^j) → Routing.Flag (Fin s), Direct D ε := by
  obtain ⟨a,K,d,ha,hx,h⟩ := with_slack (show 0 < ε/2/2/2 by linarith) (by linarith)
  refine ⟨K+6,(a+1)*d*7+1,?_⟩
  intro s
  obtain ⟨n,p,t,hp,hs,hn,hp',ht,ht',R,hR⟩ := h s
  obtain ⟨hl,hb,hside⟩ := padding ha hp.out.two_le hs hp'
  have he' := preserve (show ε/2/2 < 1 by linarith) ha hx (show 1 ≤ n by omega) hside
  let σ : Fin (s^3) ≃ (Fin 3 → Fin s) := Fintype.equivOfCardEq (by simp)
  let e : Fin (side n s p) ≃ Routing.Address (ZMod p) (s^3) n :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      simp only [Routing.Address,Port,Fintype.card_fin,Fintype.card_prod,Fintype.card_option,
        Fintype.card_bool,ZMod.card,side])
  have hsolve : Solves (flag R σ e) (ε/2/2) := by
    intro F f hf
    obtain ⟨_,_,hL⟩ := hR F
    obtain ⟨L,hg⟩ := hL hf
    exact ⟨wide R σ e L,fun C => literal_gap R σ e C _ L (hg C) he'⟩
  have hn' : n ≤ side n s p := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨j,h1,h2,D,hD⟩ := dyadic_lift he hu ha hx hp.out.two_le (hp'.trans hn') hsolve
  refine ⟨j,hl.trans h1,?_,D,hD⟩
  rw [pow_succ']
  exact (show 3*2^j ≤ 6*side n s p by omega).trans
    (Nat.mul_le_mul (by omega) ((polynomial ha hn hb).trans (Nat.pow_le_pow_left (by omega) _)))

theorem dyadic_bits {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ j : ℕ, s ≤ 2^j ∧ 3*2^j ≤ (K+s)^d ∧
    ∀ (F : Type) [Field F] [Finite F] (w : ℕ) (enc : F ↪ (Fin w → Bool)),
      Fintype.card (Index (2^j) w) ≤ w*(K+s)^(4*d) ∧
      ∃ output : Index (2^j) w → Wire s, ∀ X : Bit s → Bool,
        ∃ B : Fin (2^j) × Fin (2^j) → Square F (3*2^j),
          (∀ k, Wire.read X (output k) = signal enc B k) ∧ LinearIndependent F B ∧
          Separates (Submodule.span F (Set.range B)) ε (∃ x, Satisfies (formula X) x) := by
  obtain ⟨K,d,h⟩ := dyadic_basis he hu
  refine ⟨K,d,?_⟩
  intro s
  obtain ⟨m,hs,hm,D,hD⟩ := h s
  refine ⟨m,hs,hm,?_⟩
  intro F f hf w enc
  obtain ⟨U,_,hU⟩ := hD F
  exact ⟨(counts hm).2,project D U enc,fun X =>
    ⟨chooseBasis D U (formula X),bits D U enc X,hU (formula X)⟩⟩

end Outer.Penalty
#print axioms Outer.Penalty.dyadic_basis
#print axioms Outer.Penalty.dyadic_bits
