import CommonRound
open Module Finset TableCode Shortening Transport AxisFit
open scoped Classical
noncomputable section
namespace Outer
namespace Template
variable {T I K : Type} [Field T] [Fintype I] [Field K] [Fintype K]
    {p cap L n m r : ℕ} {μ : ℝ}

theorem sequence [CharP K p] (hs : Schedule K p cap L μ n m r)
    (H : Template T I K) (hw : H.shape.width = n) :
    ∃ Y : ℕ → Template T I K, Y r = H ∧ (Y 0).shape.width = m ∧ H.shape.tables ≤ (Y 0).shape.tables ∧
      (Y 0).shape.count ≤ (growth (Fintype.card K) L)^r * H.shape.count ∧
      ((Y 0).Single ∨ Y 0 = H) ∧ ∀ j < r, ∀ C, Stage.Replace L cap μ ((Y j).stage C) ((Y (j+1)).stage C) := by
  induction hs generalizing H with
  | stop m =>
    exact ⟨fun _ => H,rfl,hw,le_rfl,by simp,Or.inr rfl,fun j hj => False.elim (by omega)⟩
  | @more d t m r hL hr _ ih =>
    obtain ⟨S,hw',ht,hc,hg,hp⟩ := H.shorten hw (show 2*H.shape.width+2 ≤ lengthBound L by
      unfold lengthBound; omega) hr
    obtain ⟨Z,hZ,h0,ht',hc',hG,hR⟩ := ih S hw'
    let Y (j : ℕ) := if j = r+1 then H else Z j
    have hy (j : ℕ) (hj : j ≤ r) : Y j = Z j := if_neg (by omega)
    have hy' : Y (r+1) = H := if_pos rfl
    refine ⟨Y,hy',by rw [hy 0 (by omega),h0],?_,?_,?_,?_⟩
    · rw [hy 0 (by omega)]
      exact ht.trans ht'
    · have h1 : S.shape.count ≤ growth (Fintype.card K) L * H.shape.count := by
        refine hc.trans ?_
        unfold growth
        gcongr
        omega
      rw [hy 0 (by omega),pow_succ,mul_assoc]
      exact hc'.trans (Nat.mul_le_mul_left _ h1)
    · rw [hy 0 (by omega)]
      exact Or.inl (hG.elim id fun he => he.symm ▸ hg)
    intro j hj
    by_cases h : j = r
    · subst j
      rw [hy r le_rfl,hZ,hy']
      exact hp
    rw [hy j (by omega),hy (j+1) (by omega)]
    exact hR j (by omega)

end Template
end Outer
#print axioms Outer.Template.sequence
