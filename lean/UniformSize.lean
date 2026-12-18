import DyadicChoice
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p q u c : ℕ}

theorem exponent {ε : ℝ} (he : 0 < ε) : ∃ a : ℕ, 1 ≤ a ∧ 40 ≤ (a:ℝ)*ε := by
  obtain ⟨a,ha⟩ := exists_nat_gt (40/ε)
  have hh := (div_lt_iff₀ he).mp ha
  have h0 : a ≠ 0 := by intro h; norm_num [h] at hh
  exact ⟨a,by omega,hh.le⟩

structure Scale (a b p q u : ℕ) : Prop where
  large : Large a u (2^u)
  base_eq : b = base u
  first : p.Prime
  second : q.Prime
  p_lo : b^160 < p
  p_hi : p ≤ b^161
  q_lo : p^(2^u) < q
  q_hi : q ≤ p^(2^u+1)

theorem scales (ha : 1 ≤ a) (M : ℕ) :
    ∃ K : ℕ, ∀ s : ℕ, ∃ u b p q : ℕ, Scale a b p q u ∧ M ≤ b ∧ s ≤ b^b ∧
      p^((a+14)*b) ≤ (K+s)^(8*161*(a+14)) := by
  obtain ⟨K,hK⟩ := pick ha M
  refine ⟨K,?_⟩
  intro s
  obtain ⟨i,hi,hm,hs,hsize⟩ := hK s
  have h0 : 100 ≤ base i := (hi.b_sizes rfl).1
  obtain ⟨p,hp,h1,h2⟩ := prime_choice (k:=160) (show 2 ≤ base i by omega)
  obtain ⟨q,hq,h3,h4⟩ := prime_choice (k:=2^i) hp.two_le
  exact ⟨i,base i,p,q,⟨hi,rfl,hp,hq,h1,h2,h3,h4⟩,hm,hs,output_bound h2 hsize⟩

namespace Scale
variable (h : Scale a b p q u)
include h

theorem basic : 100 ≤ b ∧ b < p ∧ p < q ∧ q ≤ p^(3*b) ∧ b^b ≤ p^(3*b) := by
  have hb := (h.large.b_sizes h.base_eq).1
  have hp := smaller hb h.p_lo
  have h1 := h.large.size_q
  have h2 : 2^u ≤ b := h.base_eq.symm ▸ Nat.le_self_pow (by decide : 2 ≠ 0) _
  have h3 : p ≤ p^(2^u) := Nat.le_self_pow (by positivity) _
  exact ⟨hb,hp,h3.trans_lt h.q_lo,h.q_hi.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    (Nat.pow_le_pow_left hp.le b).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem system [Fact q.Prime] {I : Type} [Fintype I] (C : ClauseSet I)
    (hi : Fintype.card I ≤ b^b) :
    ∃ S : Stage (ZMod q), Sized S a b p (∃ x, Satisfies C x) := by
  let : Fact p.Prime := ⟨h.first⟩
  exact achieve (ZMod q) (ZMod.card p) (ZMod.card q) h.large h.base_eq h.p_lo h.p_hi h.q_lo h.q_hi C hi

end Scale
variable {Q : Type} [Field Q] [Fintype Q] {S : Stage Q} {P : Prop}

theorem Sized.bounds (h : Sized S a b p P) (hp : 100 ≤ p) :
    b ≤ Entries S ∧ S.count ≤ p^((a+14)*b) := by
  have hs : S.tables ≤ Entries S := by
    rw [Entries,S.entries]
    exact Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos _)
  have h1 : b ≤ p^(3*b) := by
    have h2 : b < 2^b := Nat.lt_two_pow_self
    exact h2.le.trans ((Nat.pow_le_pow_left (by omega : 2 ≤ p) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  exact ⟨h1.trans (h.lower.trans hs),h.count.trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))⟩

end Outer.Parameters
#print axioms Outer.Parameters.scales
#print axioms Outer.Parameters.Scale.system
#print axioms Outer.Parameters.Sized.bounds
