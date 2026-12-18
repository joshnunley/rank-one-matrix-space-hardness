import CommonSchedule
open Module Finset TableCode Shortening Transport AxisFit
open scoped Classical
noncomputable section
namespace Outer
variable {Q T I : Type} [Field Q] [Field T] [Fintype Q] [Fintype T] [Fintype I]
    {b h p q l cap L m r : ℕ} {ν β μ : ℝ}

theorem family_gap (Q : Type) [Field Q] [Fintype Q] [CharP Q q] [CharP T p]
    (hi : Fintype.card I ≤ b^b) (hq : Fintype.card T ≤ Fintype.card Q)
    (a : Ready T b h p l cap ν β)
    (hs : Schedule Q q cap L μ (initial b h (Fintype.card T)) m r)
    (hm : m < initial b h (Fintype.card T))
    (hμ : 0 ≤ μ) (he : μ * (2*cost (lengthBound L))^r ≤ β) :
    ∃ H : Template T I Q, H.shape.width = m ∧ (Fintype.card T)^(3*b) ≤ H.shape.tables ∧
      H.shape.count ≤ (growth (Fintype.card Q) L)^r * gross b h (Fintype.card T) ∧
      H.Single ∧ ∀ C, Gap (H.stage C) cap (∃ x, Satisfies C x) := by
  obtain ⟨H,hw,ht,hc,hr⟩ := common_outer Q hi hq a
  obtain ⟨Y,rfl,h0,h1,h2,hG,h3⟩ := Template.sequence hs H hw
  have hg : (Y 0).Single := by
    rcases hG with hg | hg
    · exact hg
    rw [hg,hw] at h0
    exact (hm.ne h0.symm).elim
  exact ⟨Y 0,h0,ht.trans h1,h2.trans (Nat.mul_le_mul_left _ hc),hg,
    fun C => sequence_gap (fun j => (Y j).stage C) _ hμ he (fun j hj => h3 j hj C)
      (hr C).1 (hr C).2⟩

end Outer
namespace Outer.Parameters
variable {a b p q u c : ℕ}
theorem simultaneous {T : Type} [Field T] [Fintype T] [CharP T p]
    (Q : Type) [Field Q] [Fintype Q] [CharP Q q] (ht : Fintype.card T = p)
    (hQ : Fintype.card Q = q) (H : Large a u c) (hb : b = c^2)
    (hp : b^160 < p) (hp' : p ≤ b^161) (hq : p^c < q) (hq' : q ≤ p^(c+1))
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ b^b) :
    ∃ S : Template T I Q, S.Single ∧ ∀ C, Sized (S.stage C) a b p (∃ x, Satisfies C x) := by
  obtain ⟨hb0,ha⟩ := H.b_sizes hb
  have hbp := smaller hb0 hp
  have hp0 : 100 ≤ p := by omega
  have hpc : p ≤ p^c := by
    have := H.size_q
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ c by omega)
  have hfields : Fintype.card T ≤ Fintype.card Q := by rw [ht,hQ]; omega
  have ready := prepare T ht hb0 ha hp hp'
  have rooms := all_rooms Q hQ H hp0 hq hq' hb
  have start := (program_size hb0 ha rfl hp).1
  obtain ⟨hl,hr⟩ := H.rounds hb hp'
  obtain ⟨m,r,hm,hr',s⟩ := schedule_log H.pos H.size_q.1 rooms _ _ start (start.trans hl)
  have schedule : Schedule Q q (budget a b p) (limit p) (loss u p)
      (initial b (depth a b) (Fintype.card T)) m r := by rw [ht]; exact s
  have hrr := hr'.trans hr
  have hn : m < initial b (depth a b) (Fintype.card T) := by
    rw [ht]
    have hle : (a+8)*c ≤ b := by
      rw [hb,sq]
      exact Nat.mul_le_mul_right _ H.size_q.2.1
    have hp1 : p ≤ initial b (depth a b) p := by
      unfold initial CrossField.slots tests
      have h1 := Nat.le_mul_of_pos_right
        ((2*p+1)*imageWidth b (depth a b)+(Outer.size b (depth a b)+11*p)*4)
        (show 0 < Outer.size b (depth a b)+1 by omega)
      omega
    exact (hm.trans hle).trans_lt (hbp.trans_le hp1)
  obtain ⟨S,hw,ht',hc,hg,hgap⟩ := family_gap Q hi hfields ready schedule hn
    (loss_pos hp0 u) (error_budget H hp0 hrr)
  rw [ht] at ht'
  rw [hQ,ht] at hc
  refine ⟨S,hg,fun C => ⟨ht',hc.trans (total_cost H hb hp hq' hrr),?_,hgap C⟩⟩
  change Entries S.shape ≤ _
  rw [Entries,S.shape.entries,hQ,hw]
  exact entries_bound H hb hp hq' hrr hm (S.shape.tables_le.trans hc)


theorem Scale.common (h : Scale a b p q u) [Fact p.Prime] [Fact q.Prime]
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ b^b) :
    ∃ S : Template (ZMod p) I (ZMod q), S.Single ∧ ∀ C, Sized (S.stage C) a b p (∃ x, Satisfies C x) :=
  simultaneous (ZMod q) (ZMod.card p) (ZMod.card q) h.large h.base_eq h.p_lo h.p_hi h.q_lo h.q_hi hi

end Outer.Parameters
#print axioms Outer.family_gap
#print axioms Outer.Parameters.Scale.common
