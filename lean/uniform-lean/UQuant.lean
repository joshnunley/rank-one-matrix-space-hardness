import USearch

namespace HardRank
variable {X : Type} {A : View X} {n : X → Nat}
open scoped Classical

theorem Test.ball (hn : NatCan A n) (P : X → Nat → Prop)
    (test : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : Y → Nat}, Access A B u → NatCan B j →
      (∀ y, j y < n (u y)) → Test B (fun y => P (u y) (j y))) :
    Test A (fun x => ∀ i, i < n x → P x i) := by
  let ok (x : X) (k : Nat) := ∀ i, i < k → P x i
  let st (x : X) (k : Nat) := V.bit (Decidable.decide (ok x k))
  have hz : Can A (fun x => st x 0) := by
    apply Can.cong (BitCan.lit A true)
    intro x; simp [st,ok]
  have hs : ∀ x i, i < n x → (st x i).weight ≤ 3 := by
    intro x i _
    unfold st
    cases Decidable.decide (ok x i) <;> simp [V.bit]
  apply Test.of_decide
  apply Can.iterate hn st hz (Small.const _ 3) hs
  intro Y B u i a hi hprev hlt
  have h0 : Test B (fun y => ok (u y) (i y)) := Test.of_decide hprev
  have h1 := h0.and (test a hi hlt)
  have h : Test B (fun y => ok (u y) (i y + 1)) := by
    apply h1.cong
    intro y
    constructor
    · rintro ⟨b,c⟩ j hj
      by_cases e : j = i y
      · exact e ▸ c
      · exact b j (by omega)
    · intro z; exact ⟨fun j hj => z j (by omega),z _ (by omega)⟩
  exact h.decide

theorem Test.bex (hn : NatCan A n) (P : X → Nat → Prop)
    (test : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : Y → Nat}, Access A B u → NatCan B j →
      (∀ y, j y < n (u y)) → Test B (fun y => P (u y) (j y))) :
    Test A (fun x => ∃ i, i < n x ∧ P x i) := by
  apply (Test.ball hn (fun x i => ¬P x i) (fun a b c => (test a b c).not)).not.cong
  intro x; simp

theorem Test.allFin (hn : NatCan A n) (P : (x : X) → Fin (n x) → Prop)
    (test : ∀ {Y : Type} {B : View Y} {u : Y → X} (j : (y : Y) → Fin (n (u y))),
      Access A B u → NatCan B (fun y => (j y).val) → Test B (fun y => P (u y) (j y))) :
    Test A (fun x => ∀ i, P x i) := by
  have h : Test A (fun x => ∀ i, i < n x → ∀ h : i < n x, P x ⟨i,h⟩) := by
    apply Test.ball hn (fun x i => ∀ h : i < n x, P x ⟨i,h⟩)
    intro Y B u j hu hj hlt
    apply (test (fun y => ⟨j y,hlt y⟩) hu hj).cong
    exact fun y => ⟨fun h _ => h,fun h => h (hlt y)⟩
  exact h.cong fun _ => ⟨fun h i => h i.val i.isLt i.isLt,fun h i hi _ => h ⟨i,hi⟩⟩

end HardRank
#print axioms HardRank.Test.allFin
