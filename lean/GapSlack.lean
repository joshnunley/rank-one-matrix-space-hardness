import LiteralMask
import ScaleDegree
open Finset Shortening AxisFit DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Routing
open Parameters
theorem explicit_size {a : ℕ} {ε : ℝ} (he : 0 < ε) (hu : ε < 1)
    (ha : 1 ≤ a) (ha' : 40 ≤ (a:ℝ)*ε) (s : ℕ) :
    let i := Parameters.index a (s^a)
    let p := (primes i).1
    ∃ n t : ℕ, ∃ _inst : Fact p.Prime,
      s^a ≤ n ∧ n ≤ (overhead a+s^a)^(8*161*(a+14)) ∧ p^a ≤ n ∧ 0 < t ∧ t ≤ n ∧
      ∃ R : Fin n → Test (ZMod p) (Fin s), Universal R t ε := by
  let i := Parameters.index a (s^a)
  let b := base i
  let p := (primes i).1
  let q := (primes i).2
  have hh : Scale a b p q i ∧ s^a ≤ b^b ∧
      p^((a+14)*b) ≤ (overhead a+s^a)^(8*161*(a+14)) := search ha (s^a)
  obtain ⟨h,hs,hp⟩ := hh
  let : Fact p.Prime := ⟨h.first⟩
  let : Fact q.Prime := ⟨h.second⟩
  obtain ⟨S,hg,hS⟩ := h.common (I:=Fin s) (by simpa using (Nat.le_self_pow (show a ≠ 0 by omega) s).trans hs)
  obtain ⟨hb,hbp,_,_,hx⟩ := h.basic
  have hp0 : 100 ≤ p := by omega
  let n := Entries S.shape
  have h0 : S.shape.tables ≤ n := by
    rw [show n = Fintype.card (S.shape.I × S.shape.V) by rfl,S.shape.entries]
    exact Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos _)
  have ht : 0 < S.shape.tables := Fintype.card_pos
  have hl : p^(3*b) ≤ S.shape.tables := (hS (blank _)).lower
  have hn : p ≤ n := (Nat.le_self_pow (show 3*b ≠ 0 by omega) _).trans (hl.trans h0)
  have hab : a ≤ b := (h.large.b_sizes h.base_eq).2
  have hh : p^a ≤ n := (Nat.pow_le_pow_right (by omega : 0 < p) (show a ≤ 3*b by omega)).trans
    (hl.trans h0)
  have hd := h.loss_absorbed he ha' (hl.trans h0) (hS (blank _)).length
  let e := Fintype.equivFin (S.shape.I × S.shape.V)
  refine ⟨n,S.shape.tables,inferInstance,hs.trans (hx.trans (hl.trans h0)),
    (hS (blank _)).length.trans hp,hh,ht,h0,one_space S e hg (by omega) hd ?_⟩
  intro C F f
  exact ((hS C).conclusion hp0 hu ha' (show 0 < n by omega) hd F e).1

theorem with_slack {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ a K d : ℕ, 1 ≤ a ∧ 40 ≤ (a:ℝ)*ε ∧ ∀ s : ℕ, ∃ n p t : ℕ, ∃ _inst : Fact p.Prime,
      s^a ≤ n ∧ n ≤ (K+s^a)^d ∧ p^a ≤ n ∧ 0 < t ∧ t ≤ n ∧
      ∃ R : Fin n → Test (ZMod p) (Fin s), Universal R t ε := by
  obtain ⟨a,ha,ha'⟩ := exponent he
  refine ⟨a,overhead a,8*161*(a+14),ha,ha',?_⟩
  intro s
  obtain ⟨n,t,hp,h⟩ := explicit_size he hu ha ha' s
  exact ⟨n,_,t,hp,h⟩

end Outer.Routing
#print axioms Outer.Routing.explicit_size
#print axioms Outer.Routing.with_slack
