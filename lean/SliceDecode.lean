import SliceDigits
import SourceDistance
open Finset WeightedTables Shortening TableCode AxisFit DistanceRank Filter
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T K U I A J D F : Type} [Fintype T] [Field T] [Field K]
    [Field F] [Fintype A] [Fintype D] {C : ClauseSet U}
    {v : T → K} {H : Checks I A J D} {b s p cap rows digits w h l N : ℕ} {ν β : ℝ}

def target (b : ℕ) : ℝ := 1/(64*(↑(3*b:ℕ):ℝ)*(↑(2*b:ℕ)+1))

theorem SliceSpec.extracts (F : Type) [Field F] [CharP T p] {R : Reader K C (3*b) s (2*b)}
    (S : SliceSpec R v H) (d : S.Encoding rows digits w h) (hb : 3 ≤ b)
    (hr : EvalRoom T p cap rows digits w h l ν)
    (hc : Bounded H N) (hv : 0 ≤ ν) (hβ : 0 ≤ β)
    (ht : (N+1:ℝ)*β ≤ 1/2)
    (he : (b:ℝ)^20*(ν+(2*N+1:ℝ)*β) ≤ 1) : Extracts F H R v cap β (target b) := by
  apply extracts_of_clean hc hβ
  intro M hM hm y hy
  let k := (M:ℝ) - (N+1:ℝ)*(β*M)
  let e := (2*N+1:ℝ)*(β*M)
  let a := ν*M+e
  have hh : (M:ℝ) ≤ 2*k := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) M)]
  have hk : 0 < k := by linarith only [hh,Nat.cast_pos (α:=ℝ) |>.mpr hM]
  have ha : 0 ≤ a := by unfold a e; positivity
  have h1 : e ≤ a := le_add_of_nonneg_left (by positivity)
  have h2 : (b:ℝ)^20*a ≤ 2*k := by
    unfold a e
    linarith only [hh,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) M)]
  have h3 : (S.grid y hy.2.2.1).Large k := by
    apply S.large
    obtain ⟨u,hu⟩ := hy.2.1
    exact ⟨u,sub_le_iff_le_add.mpr hu⟩
  have h4 := S.budget hy hm hv (S.sparse d hr)
  exact ⟨S.labels y,inferInstance,h4.paths ha h1 (by omega) h3 (digit_room hb ha hk h2)⟩

/-- Backward decoding from the declared local check system. No route,
average collision estimate, local agreement or decoded information
is supplied by the caller. -/
theorem decode_slices [CharP T p] {R : Reader K C (3*b) s (2*b)}
    (S : SliceSpec R v H) (d : S.Encoding rows digits w h) (hb : 3 ≤ b)
    (hp : b^48 < Fintype.card T) (hi : Function.Injective v)
    (hr : EvalRoom T p cap rows digits w h l ν)
    (hc : Bounded H N) (hv : 0 ≤ ν) (hβ : 0 ≤ β)
    (ht : (N+1:ℝ)*β ≤ 1/2)
    (he : (b:ℝ)^20*(ν+(2*N+1:ℝ)*β) ≤ 1)
    (M : ℕ) (hM : 0 < M) (hm : M ≤ cap) (hy : Within F H M (β*M)) :
    ∃ x, Satisfies C x :=
  decode_tables hi (by omega) (fitting_size hb hp) le_rfl
    (S.extracts F d hb hr hc hv hβ ht he) M hM hm hy

end Transport
#print axioms Transport.SliceSpec.extracts
#print axioms Transport.decode_slices
