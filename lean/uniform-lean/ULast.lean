import URounds

open Shortening Outer Outer.Parameters TableCode
noncomputable section
namespace HardRank

/-- Semantic interface of the initial compiler: exactly the conclusions
    needed from Outer.compile, with the actual presentation retained. -/
structure Seed {K : Type} [Field K] (D : Deck K) (a b p : ℕ) (P : Prop) : Prop where
  width : D.d = initial b (depth a b) p
  low : p^(3*b) ≤ D.S.tables
  count : D.S.count ≤ gross b (depth a b) p
  yes : P → ∃ x, Consistent D.S.checks x
  no : ∀ (F : Type) [Field F], ∀ M : ℕ, 0 < M → M ≤ budget a b p →
    Within F D.S.checks M (tolerance p * M) → P

variable {K : Type} [Field K] [Fintype K] {a b p q u : ℕ} {P : Prop}
    {D : Deck K} (R : Rule K q) (h : Scale a b p q u)
    (hk : Fintype.card K = q) (s : Seed D a b p P)

include h in
theorem scale_high : 100 ≤ p := h.basic.1.trans h.basic.2.1.le

omit [Field K] in
include h hk in
theorem rooms : Available K q (budget a b p) (limit p) a (2^u) (loss u p) :=
  all_rooms K hk h.large (scale_high h) h.q_lo h.q_hi h.base_eq

omit [Fintype K] in
include h s in
theorem seed_width : D.d ≤ limit p := by
  obtain ⟨hb,ha⟩ := h.large.b_sizes h.base_eq
  exact s.width.trans_le (program_size hb ha rfl h.p_lo).1

include h hk s in
theorem stages (i : ℕ) (hi : i ≤ u^2) :
    let W := Rule.rounds a (2^u) R D i
    W.d ≤ limit p ∧ D.S.tables ≤ W.S.tables ∧
    W.S.count ≤ growth q (limit p) ^ i * gross b (depth a b) p ∧
    W.S.count ≤ p^((a+14)*b) := by
  intro W
  obtain ⟨hw,ht,hs⟩ := Rule.bound R D h.large.pos h.large.size_q.1 (rooms h hk)
    (seed_width h s) i
  rw [hk] at hs
  have hcount := hs.trans (Nat.mul_le_mul_left _ s.count)
  exact ⟨hw,ht,hcount,(hcount.trans (total_cost h.large h.base_eq h.p_lo h.q_hi hi)).trans
    (Nat.pow_le_pow_right h.first.pos (Nat.mul_le_mul_right _ (by omega)))⟩

include h hk s in
theorem last :
    Sized (Rule.rounds a (2^u) R D (u^2)).S a b p P := by
  let W := Rule.rounds a (2^u) R D (u^2)
  obtain ⟨hl,hr⟩ := h.large.rounds h.base_eq h.p_hi
  have hw := seed_width h s
  obtain ⟨m,r,eq,hm,hr',_⟩ := computed_schedule h.large.pos h.large.size_q.1
    (rooms h hk) _ _ hw (hw.trans hl)
  have hle : r ≤ u^2 := hr'.trans hr
  have hf : (iterate a (2^u) D.d).2 ≤ u^2 := by rw [eq]; exact hle
  have hc := Rule.chain R D h.large.pos h.large.size_q.1 (rooms h hk) hw _ hf
  rw [eq] at hc
  obtain ⟨he,Y,h0,hy,hs⟩ := hc
  have hyes : P → ∃ x, Consistent (Y r).checks x := by rw [hy]; exact s.yes
  have hno : ∀ (F : Type) [Field F], ∀ M : ℕ, 0 < M → M ≤ budget a b p →
      Within F (Y r).checks M (tolerance p * M) → P := by rw [hy]; exact s.no
  have hg := sequence_gap Y P (loss_pos (scale_high h) u)
    (error_budget h.large (scale_high h) hle) hs hyes hno
  rw [h0] at hg
  obtain ⟨_,ht,hc,_⟩ := stages R h hk s (u^2) le_rfl
  refine ⟨s.low.trans ht,hc.trans (total_cost h.large h.base_eq h.p_lo h.q_hi le_rfl),?_,hg⟩
  change Entries W.S ≤ _
  have hm' : W.S.width ≤ (a+8)*2^u := W.width.symm.trans_le (he.trans_le hm)
  rw [Entries,W.S.entries,hk]
  exact entries_bound h.large h.base_eq h.p_lo h.q_hi le_rfl hm' (W.S.tables_le.trans hc)

end HardRank
#print axioms HardRank.stages
#print axioms HardRank.last
