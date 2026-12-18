import IndependentFields
open Module Finset TableCode Shortening Transport
open scoped Classical
noncomputable section
namespace CrossField
variable {T Q A D I J Z : Type} [Field T] [Field Q] [AddCommGroup A] [Module T A]
    [AddCommGroup D] [Module T D] {n m N : ℕ} [Fintype Z]
    {L : LocalSystem T I A J D N} {e : T ↪ Q}

def slots (z m N n : ℕ) := n + (z*m+N*4)*(n+1)

theorem slot_card : Fintype.card (Slot Z m N n) = slots (Fintype.card Z) m N n := by
  simp only [Slot,Reg,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,slots]

theorem rule_card : Fintype.card (Rule Z m N n) = slots (Fintype.card Z) m N n + N := by
  simp only [Rule,Gate,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,slots]
  ring

namespace Data
variable (W : Data L e Z n m)
theorem bounded : Bounded W.program.system (slots (Fintype.card Z) m N n + N) := by
  intro i
  refine ⟨univ.image (W.valid i),card_image_le.trans ?_,?_⟩
  · rw [card_univ,rule_card]
  intro f
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact ⟨(i,p),rfl,rfl⟩
  · rintro ⟨⟨i,p⟩,rfl,rfl⟩
    exact mem_image.mpr ⟨p,mem_univ _,rfl⟩

variable [Fintype Q] [Fintype I] [Nonempty I] [Fintype J]

def stage : Stage Q where
  I := I
  J := J
  P := I × Rule Z m N n
  V := Slot Z m N n → Q
  fi := inferInstance
  fj := inferInstance
  fp := inferInstance
  fv := inferInstance
  ni := inferInstance
  add := inferInstance
  modK := inferInstance
  code := W.program

theorem width : W.stage.width = slots (Fintype.card Z) m N n :=
  (finrank_pi Q).trans slot_card

theorem count : W.stage.count =
    Fintype.card I + Fintype.card J + Fintype.card I * (slots (Fintype.card Z) m N n + N) := by
  change Fintype.card I + Fintype.card J + Fintype.card (I × Rule Z m N n) = _
  rw [Fintype.card_prod,rule_card]

end Data
end CrossField
#print axioms CrossField.Data.bounded
#print axioms CrossField.Data.count
