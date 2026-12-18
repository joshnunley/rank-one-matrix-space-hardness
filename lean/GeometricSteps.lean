import ReadyBounds
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

variable {Q : Type} [Fintype Q] {D cap L : ℕ} {μ : ℝ}

theorem split_width (ha : 1 ≤ a) (hc : 100 ≤ c) (hD : (a+8)*c < D) :
    ∃ d t : ℕ, D = d+t+t ∧ 0 < t ∧ t < d ∧ (a+2)*c ≤ d-t ∧
      8*a*(d+t+4)+D ≤ 8*a*D ∧ t = D/(8*a)+5 := by
  let t := D/(8*a)+5
  have h1 : 8*a*t ≤ D+40*a := by
    unfold t
    linarith only [Nat.mul_div_le D (8*a)]
  have h2 : D+32*a ≤ 8*a*t := by
    unfold t
    linarith only [Nat.lt_div_mul_add (a:=D) (by omega : 0 < 8*a)]
  have h3 : (a+2)*c+3*t ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8*a)
    have h4 : 3*D + 8*a*((a+8)*c) ≤ 8*a*D + 3*((a+8)*c) := by
      nlinarith only [show 3 ≤ 8*a by omega,hD]
    have h5 := Nat.mul_le_mul_left a hc
    have h6 := Nat.mul_le_mul_right c ha
    linarith only [h1,h4,h5,h6]
  let d := D-t-t
  have ht : 0 < t := Nat.succ_pos _
  have hl : 0 < (a+2)*c := by positivity
  have he : D = d+t+t := by unfold d; omega
  refine ⟨d,t,he,ht,by omega,by omega,?_,rfl⟩
  linarith only [h2,congrArg (fun x => 8*a*x) he]

def Available (Q : Type) [Fintype Q] (q cap L a c : ℕ) (μ : ℝ) :=
  ∀ d t, d+t+t ≤ L → 0 < t → t < d → (a+2)*c ≤ d-t → Room Q q d t cap μ

/-- Compute the final width and number of rounds using just integers.
The term at each recursive call is the new register width. -/
def iterate (a c D : ℕ) : ℕ × ℕ :=
  if (a+8)*c < D ∧ 4 < D then
    let r := iterate a c (D-(D/(8*a)+5)+4)
    (r.1,r.2+1)
  else (D,0)
termination_by D
decreasing_by
  have := Nat.zero_le (D/(8*a))
  omega

def Reaches (Q : Type) [Fintype Q] (q cap L a c : ℕ) (μ : ℝ) (D fuel : ℕ) :=
  ∃ m r, iterate a c D = (m,r) ∧ m ≤ (a+8)*c ∧ r ≤ fuel ∧ Schedule Q q cap L μ D m r

theorem halve (ha : 1 ≤ a) (hc : 100 ≤ c) (h : Available Q q cap L a c μ)
    (S R : ℕ) (ih : ∀ D ≤ L, D ≤ S → Reaches Q q cap L a c μ D R)
    (k D : ℕ) (hD : D ≤ L) (hk : 8*a*D ≤ 8*a*S+k*S) :
    Reaches Q q cap L a c μ D (R+k) := by
  induction k generalizing D with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at hk
    exact ih D hD (Nat.le_of_mul_le_mul_left hk (by omega))
  | succ k step =>
    by_cases he : D ≤ S
    · obtain ⟨m,r,eq,hm,hr,hs⟩ := ih D hD he
      exact ⟨m,r,eq,hm,by omega,hs⟩
    by_cases hs : D ≤ (a+8)*c
    · exact ⟨D,0,by rw [iterate,if_neg (by omega)],hs,by omega,Schedule.stop D⟩
    obtain ⟨d,t,rfl,ht,ht',hd,hl,heq⟩ := split_width ha hc (lt_of_not_ge hs)
    have hL : d+t+4 ≤ L := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8*a)
      exact (le_trans (Nat.le_add_right _ _) hl).trans (Nat.mul_le_mul_left _ hD)
    rw [Nat.succ_mul k S] at hk
    obtain ⟨m,r,eq,hm,hr,hs'⟩ := step (d+t+4) hL (by omega)
    refine ⟨m,r+1,?_,hm,by omega,Schedule.more hD (h d t hD ht ht' hd) hs'⟩
    have hx : 4 < d+t+t := by have := Nat.zero_le ((d+t+t)/(8*a)); omega
    rw [iterate,if_pos (show (a+8)*c < d+t+t ∧ 4 < d+t+t by omega),← heq,
      Nat.add_sub_cancel,eq]

theorem computed_schedule (ha : 1 ≤ a) (hc : 100 ≤ c) (h : Available Q q cap L a c μ)
    (l D : ℕ) (hD : D ≤ L) (hl : D ≤ 2^l) : Reaches Q q cap L a c μ D (l*(8*a)) := by
  induction l generalizing D with
  | zero =>
    have hs : 1 ≤ (a+8)*c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact ⟨D,0,by rw [iterate,if_neg (by omega)],hl.trans hs,by omega,Schedule.stop D⟩
  | succ l ih =>
    rw [Nat.succ_mul]
    apply halve ha hc h (2^l) _ ih _ _ hD
    rw [← Nat.mul_add,← two_mul,← pow_succ']
    exact Nat.mul_le_mul_left _ hl

theorem schedule_log (ha : 1 ≤ a) (hc : 100 ≤ c) (h : Available Q q cap L a c μ)
    (l D : ℕ) (hD : D ≤ L) (hl : D ≤ 2^l) :
    ∃ m r, m ≤ (a+8)*c ∧ r ≤ l*(8*a) ∧ Schedule Q q cap L μ D m r := by
  obtain ⟨m,r,_,hm,hr,hs⟩ := computed_schedule ha hc h l D hD hl
  exact ⟨m,r,hm,hr,hs⟩

end Outer.Parameters
#print axioms Outer.Parameters.computed_schedule
#print axioms Outer.Parameters.split_width
#print axioms Outer.Parameters.schedule_log
