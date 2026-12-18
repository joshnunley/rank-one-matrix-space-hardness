import ShortStage
open Module TableCode
open scoped Classical
noncomputable section
namespace Shortening

variable {K : Type} [Field K] [Fintype K] {p cap L n m r : ℕ} {μ : ℝ}

/-- Only integer widths, interpolation room and a common error
allowance enter the schedule. No labels or programs enter it. -/
inductive Schedule (K : Type) [Fintype K] (p cap L : ℕ) (μ : ℝ) : ℕ → ℕ → ℕ → Prop
  | stop (m : ℕ) : Schedule K p cap L μ m m 0
  | more {d t m r : ℕ} : d+t+t ≤ L → Room K p d t cap μ →
      Schedule K p cap L μ (d+t+4) m r → Schedule K p cap L μ (d+t+t) m (r+1)

def growth (q L : ℕ) := 20*q^2*(L+1)
def lengthBound (L : ℕ) := 2*L+2

namespace Stage
def Replace (L cap : ℕ) (μ : ℝ) (S T : Stage K) :=
  Transport.Replacement S.checks T.checks (lengthBound L) cap μ

theorem sequence [CharP K p] (hs : Schedule K p cap L μ n m r)
    (H : Stage K) (hw : H.width = n) :
    ∃ Y : ℕ → Stage K, Y r = H ∧ (Y 0).width = m ∧ H.tables ≤ (Y 0).tables ∧
      (Y 0).count ≤ (growth (Fintype.card K) L)^r * H.count ∧
      ∀ j < r, Replace L cap μ (Y j) (Y (j+1)) := by
  induction hs generalizing H with
  | stop m =>
    exact ⟨fun _ => H,rfl,hw,le_rfl,by simp,fun j hj => False.elim (by omega)⟩
  | @more d t m r hL hr _ ih =>
    obtain ⟨S,hw',ht,hc,hp⟩ := H.shorten hw (show 2*H.width+2 ≤ lengthBound L by
      unfold lengthBound; omega) hr
    obtain ⟨Z,hZ,h0,ht',hc',hR⟩ := ih S hw'
    let Y (j : ℕ) := if j = r+1 then H else Z j
    have hy (j : ℕ) (hj : j ≤ r) : Y j = Z j := if_neg (by omega)
    have hy' : Y (r+1) = H := if_pos rfl
    refine ⟨Y,hy',by rw [hy 0 (by omega),h0],?_,?_,?_⟩
    · rw [hy 0 (by omega)]
      exact ht.trans ht'
    · have h1 : S.count ≤ growth (Fintype.card K) L * H.count := by
        refine hc.trans ?_
        unfold growth
        gcongr
        omega
      rw [hy 0 (by omega),pow_succ,mul_assoc]
      exact hc'.trans (Nat.mul_le_mul_left _ h1)
    intro j hj
    by_cases h : j = r
    · subst j
      rw [hy r le_rfl,hZ,hy']
      exact hp
    rw [hy j (by omega),hy (j+1) (by omega)]
    exact hR j (by omega)

end Stage
end Shortening
#print axioms Shortening.Stage.sequence
