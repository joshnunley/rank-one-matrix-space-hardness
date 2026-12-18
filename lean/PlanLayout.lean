import UpdatePlan
open Module TableCode
open scoped Classical
noncomputable section
namespace Shortening
variable {K V G U I J P : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup G] [Module K G] [AddCommGroup U] [Module K U] {k d t : ℕ}
    {H : Program K V G I J P}
namespace Plan
variable (Z : Plan H k)

theorem gate_path (p : P) :
    Z.net.Trace (base (H.atNode p)) (gate p) id 1 :=
  Network.Trace.back (D:=Z.net) (.inl (.inl p)) (Z.zero_action (e:=.inl (.inl p)) rfl) .start

theorem first_path (j : J) (b : Bool) :
    Z.net.Trace (base (H.loc j b)) (state j b 0) id 1 := by
  have h := Network.Trace.next (D:=Z.net) (.inr (j,b,none)) .start
  rw [Z.zero_action (e:=.inr (j,b,none)) rfl] at h
  exact h

theorem state_path (j : J) (b : Bool) (i : Fin (k+1)) :
    Z.net.Trace (base (H.loc j b)) (state j b i)
      (Update.run (Z.seq j b) LinearMap.id i) (2*i.val+1) := by
  induction i using Fin.induction with
  | zero => exact Z.first_path j b
  | succ i ih =>
    have h : Z.net.Trace (base (H.loc j b)) (aug j b i)
        (Update.run (Z.seq j b) LinearMap.id i.val) (2*i.val+1+1) :=
      Network.Trace.back (.inr (j,b,some (i,false))) (Z.zero_action rfl) ih
    have hn := Network.Trace.next (D:=Z.net) (.inr (j,b,some (i,true))) h
    rw [Z.act_step] at hn
    rw [show 2*i.succ.val+1 = 2*i.val+1+1+1 by simp [Nat.mul_add,add_assoc]]
    exact hn

theorem aug_path (j : J) (b : Bool) (i : Fin k) :
    Z.net.Trace (base (H.loc j b)) (aug j b i)
      (Update.run (Z.seq j b) LinearMap.id i.val) (2*i.val+1+1) :=
  Network.Trace.back (.inr (j,b,some (i,false))) (Z.zero_action rfl)
    (Z.state_path j b i.castSucc)

theorem finish_path (j : J) (b : Bool) :
    Z.net.Trace (base (H.loc j b)) (state j b (Fin.last k))
      (H.output j b) (2*k+1) := by
  rw [← Z.last]
  exact Z.state_path j b (Fin.last k)

/-- All nodes, including augmented tables, have a short path from
some input. The reverse step on an identity edge costs one. -/
def blueprint {len : ℕ} (hl : 2*k+2 ≤ len) : Z.net.Blueprint H len where
  base := base
  cover := by
    rintro ((i|p)|⟨j,b,i|i⟩)
    · exact ⟨i,id,0,Nat.zero_le _,.start⟩
    · exact ⟨_,_,_,by omega,Z.gate_path p⟩
    · exact ⟨_,_,_,by omega,Z.state_path j b i⟩
    · exact ⟨_,_,_,by omega,Z.aug_path j b i⟩
  check := by
    intro p
    exact ⟨_,1,by omega,Z.gate_path p,(Z.test p).symm⟩
  meet := by
    intro j
    refine ⟨state j true (Fin.last k),?_⟩
    rintro (_|_)
    · have h := Network.Trace.next (D:=Z.net) (.inl (.inr j)) (Z.finish_path j false)
      rw [Z.zero_action (e:=.inl (.inr j)) rfl] at h
      exact ⟨_,hl,h⟩
    · exact ⟨2*k+1,by omega,Z.finish_path j true⟩
  forward := fun x hx => ⟨Z.eval x,Z.forward x hx⟩

def compile (O : Observation K V U d t) := Z.net.split O

theorem replacement [Fintype K] {p cap len : ℕ} [CharP K p] {μ : ℝ}
    (O : Observation K V U d t) (hl : 2*k+2 ≤ len) (hr : Room K p d t cap μ) :
    Transport.Replacement (Z.compile O).system H.system len cap μ :=
  (Z.blueprint hl).replace O hr

end Plan
end Shortening
#print axioms Shortening.Plan.blueprint
#print axioms Shortening.Plan.replacement
