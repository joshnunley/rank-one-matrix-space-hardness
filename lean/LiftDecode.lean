import LiftSystem
import SliceDecode
open Module Finset WeightedTables Shortening TableCode AxisFit DistanceRank Filter
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T K U I A J D F Q : Type} [Fintype T] [Field T] [Field K] [Field Q]
    [Field F] [Fintype A] [Fintype D] {C : ClauseSet U}
    {v : T → K} {H : Checks I A J D} {b s p cap rows digits w h l N : ℕ} {ν β : ℝ}

theorem Recode.extracts (F : Type) [Field F] [CharP T p] {R : Reader K C (3*b) s (2*b)}
    {A' D' : Type} [Fintype A'] [Fintype D'] [Nonempty A] [Nonempty D]
    {G : Checks I A' J D'} (W : Recode H G)
    (S : SliceSpec R v H) (d : S.Encoding rows digits w h) (hb : 3 ≤ b)
    (hr : EvalRoom T p cap rows digits w h l ν)
    (hc : Bounded G N) (hv : 0 ≤ ν) (hβ : 0 ≤ β)
    (ht : (N+1:ℝ)*β ≤ 1/2)
    (he : (b:ℝ)^20*(ν+(2*N+1:ℝ)*β) ≤ 1) : Extracts F G R v cap β (target b) := by
  apply extracts_of_clean hc hβ
  intro M hM hm y' hy'
  obtain ⟨y,hy⟩ := W.clean hy'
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


variable {ι : Type} [Fintype ι] [AddCommGroup A] [Module T A] [AddCommGroup D]
    [Module T D] [Fintype Q] [Fintype I] [Fintype J] [Nonempty I] {N' : ℕ}

/-- The outer alphabet can use the base field. This permits a larger
field of the same characteristic throughout shortening. -/
theorem LocalSystem.extracts (F : Type) [Field F] [CharP T p]
    (L : LocalSystem T I A J D N') (φ : T →+* Q) (B : Basis ι T A)
    (u : D →ₗ[T] (ι → T)) (hu : Function.Injective u)
    {R : Reader K C (3*b) s (2*b)}
    (S : SliceSpec R v L.checks) (d : S.Encoding rows digits w h) (hb : 3 ≤ b)
    (hr : EvalRoom T p cap rows digits w h l ν) (hv : 0 ≤ ν) (hβ : 0 ≤ β)
    (hn : N = Fintype.card ι + N') (ht : (N+1:ℝ)*β ≤ 1/2)
    (he : (b:ℝ)^20*(ν+(2*N+1:ℝ)*β) ≤ 1) :
    Extracts F (L.stage φ B u).checks R v cap β (target b) := by
  subst N
  exact (L.conversion φ B u hu).extracts F S d hb hr (L.bounded φ B u) hv hβ ht he

end Transport
#print axioms Transport.LocalSystem.extracts
