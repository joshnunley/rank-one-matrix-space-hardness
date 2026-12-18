import UEvaluate
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section
variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {b h : X → ℕ}
variable {z : X → Instance} {E : (x : X) → Address (T x) (Fin (z x).vars) (b x)}
theorem verdict {P : X → Prop} (hp : Test A P) :
    Can A (fun x => V.bit (@decide (P x) (Classical.propDecidable _))) := hp.can

namespace Book
variable (H : Book A r b h z E)
include H

theorem outside {i : (x : X) → Fin (3*b x)} (hi : NatCan A (fun x => (i x).val))
    {j : (x : X) → RowId (b x)} (hj : Elem A (fun x => rowIds (b x)) j) :
    Test A (fun x => (i x).val ∈ (E x).out (j x)) := by
  let e := fun x => (Numbering.fin 3).sum (equations.prod (Numbering.fin (3*b x)))
  have hw : Elem A e (fun x => (ids (3*b x)).symm (j x)) := hj
  let f := fun (x : X) (w : Fin 3 ⊕ Eqn × Fin (3*b x)) =>
    (i x).val ∈ (E x).out (ids (3*b x) w)
  have ht : Test A (fun x => f x ((ids (3*b x)).symm (j x))) := by
    apply Test.of_decide
    unfold e at hw
    refine Can.sumCases (A.lit 3) hw (fun x w => V.bit (decide (f x w))) ?_ ?_
    · intro Y B u c a hc
      have k := (H.position (i:=i) hi).1.pull a
      apply Test.can (P:=fun y => f (u y) (.inl (c y)))
      apply (Test.eq k hc.toFin).not.cong
      intro y
      change _ ↔ (i (u y)).val ∈ (E (u y)).out (Outer.copy _ (c y))
      rw [Address.out_copy]
      change _ ↔ ∃ hi : (i (u y)).val < 3*b (u y),
        ((E (u y)).pos.symm ⟨(i (u y)).val,hi⟩).1 ≠ c y
      exact ⟨fun h => ⟨(i (u y)).isLt,fun he => h (congrArg Fin.val he)⟩,
        fun ⟨_,h⟩ he => h (Fin.ext he)⟩
    · intro Y B u w a hw
      apply Test.can (P:=fun y => f (u y) (.inr (w y)))
      apply (BitCan.lit B false).test.cong
      intro y
      change _ ↔ (i (u y)).val ∈ (E (u y)).out (Outer.aux _ (w y).1 (w y).2)
      rw [Address.out_aux]; simp
  apply ht.cong
  intro x; simp only [f,Equiv.apply_symm_apply]

theorem blankTest {p : (x : X) → Site (T x) (3*b x)}
    (hp : Elem A (fun x => sites (r x) (3*b x)) p)
    {c : (x : X) → Cell (b x) (h x)}
    (hc : Elem A (fun x => cells (b x) (h x)) c) :
    Test A (fun x => blank (E x) (p x) (c x)) := by
  have ha := (H.grid.coords hp).1
  unfold cells at hc
  obtain ⟨hl,hd⟩ := Elem.unpair (H.deg.inc.mul (H.deg.inc.mul H.width)) hc
  obtain ⟨hk,he⟩ := Elem.unpair (H.deg.inc.mul H.width) hd
  have hi := (Elem.unpair H.width he).1
  have hk' : Test A (fun x => (c x).2.1 ≠ 0) := (hk.eq (Elem.ofFin (fun x =>
    (0 : Power (b x))) (A.lit 0))).not
  have hi' : Test A (fun x => (c x).2.2.1 ≠ 0) := (hi.eq (Elem.ofFin (fun x =>
    (0 : Power (b x))) (A.lit 0))).not
  let f := fun (x : X) (o : Option (Fin (3*b x) × Fin (3*b x))) =>
    match o with
    | none => (c x).2.1 ≠ 0 ∨ (c x).2.2.1 ≠ 0
    | some (i,j) => i = j ∧ ((c x).2.2.1 ≠ 0 ∨ ((c x).2.1 ≠ 0 ∧ i.val ∈ (E x).out (c x).1))
  suffices ht : Test A (fun x => f x (p x).val.1) by
    apply ht.cong
    intro x; unfold f blank; cases (p x).val.1 <;> rfl
  apply Test.of_decide
  refine Can.optCases ha (fun x o => V.bit (decide (f x o))) ?_ ?_
  · exact verdict (P:=fun x => f x none) (hk'.or hi')
  intro Y B u ij a hρ
  unfold axes at hρ
  obtain ⟨hx,hy⟩ := Elem.unpair (H.grid.len.pull a) hρ
  have ht := (H.pull a).outside (i:=fun y => (ij y).1) hx.toFin (hl.pull a)
  exact verdict (P:=fun y => f (u y) (some (ij y)))
    ((hx.eq hy).and ((hi'.pull a).or ((hk'.pull a).and ht)))

end Book
end
end HardRank.Start

#print axioms HardRank.Start.Book.blankTest
