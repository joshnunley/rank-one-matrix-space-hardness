import GeometricSteps
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

def cut (c u : ℕ) := c - 2*u^3
def loss (u p : ℕ) : ℝ := 1/(p:ℝ)^(u^3)

structure Large (a u c : ℕ) : Prop where
  pos : 1 ≤ a
  start : 20000*a ≤ u
  cube : u^4 ≤ c
  upper : c ≤ 2^u

namespace Large
variable (H : Large a u c)
include H

theorem index : 20000 ≤ u := by have := H.pos; have := H.start; omega

theorem room : 20000*a*u^3 ≤ c := by
  calc
    _ ≤ u*u^3 := Nat.mul_le_mul_right _ H.start
    _ = u^4 := by ring
    _ ≤ c := H.cube

theorem size_q : 100 ≤ c ∧ a+8 ≤ c ∧ 4*u^2 ≤ c ∧ 10 ≤ u^3 ∧ 6*u^2+8 ≤ u^3 := by
  have h := H.index
  have h1 := H.start
  have h2 := H.cube
  have h3 : 20000*u ≤ u^2 := by rw [sq]; gcongr
  have h4 : 20000*u^2 ≤ u^3 := by rw [pow_succ u 2,mul_comm 20000]; gcongr
  have h5 : 20000*u^3 ≤ u^4 := by rw [pow_succ u 3,mul_comm 20000]; gcongr
  omega

theorem b_sizes (hb : b = c^2) : 100 ≤ b ∧ a ≤ b := by
  have := H.size_q
  have := Nat.le_mul_self c
  rw [hb,sq]
  omega

theorem cut_bounds : cut c u + 2*u^3 = c ∧ 0 < cut c u ∧ cut c u < c := by
  have h := H.room
  have h1 := H.size_q
  have h2 := Nat.mul_le_mul_right (u^3) H.pos
  rw [mul_assoc] at h
  unfold cut
  omega

theorem capacity (hb : b = c^2) : 1+a*b+(c+1) < cut c u * ((a+2)*c) := by
  have h := H.room
  have h1 := H.size_q.1
  have h2 := Nat.mul_le_mul_right (u^3) H.pos
  have h3 : 2*u^3*(a+2) ≤ c := by linarith only [h,h2]
  have h4 := Nat.mul_le_mul_right c h3
  have h5 := congrArg (fun x => x*((a+2)*c)) H.cut_bounds.1
  have h6 : 100*c ≤ c^2 := by rw [sq]; gcongr
  rw [hb]
  linarith only [h4,h5,h6,h1]

theorem rounds (hb : b = c^2) (hp : p ≤ b^161) :
    limit p ≤ 2^(1288*u) ∧ 1288*u*(8*a) ≤ u^2 := by
  constructor
  · rw [hb] at hp
    calc
      _ ≤ ((c^2)^161)^4 := Nat.pow_le_pow_left hp _
      _ ≤ (((2^u)^2)^161)^4 := by have := H.upper; gcongr
      _ = _ := by simp only [← pow_mul]; congr 1; ring
  nlinarith only [Nat.mul_le_mul_left u H.start,Nat.zero_le (u*a)]

end Large

end Outer.Parameters
#print axioms Outer.Parameters.Large.capacity
#print axioms Outer.Parameters.Large.rounds
