import UShift
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section
variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {b h : X → ℕ}

structure Shape (A : View X) (r : (x : X) → Numbering (T x)) (b h : X → ℕ) : Prop where
  grid : Grid A r (fun x => 3*b x)
  base : NatCan A b
  depth : NatCan A h

namespace Shape
variable (H : Shape A r b h)
include H

theorem pull {Y : Type} {B : View Y} {u : Y → X} (a : Access A B u) :
    Shape B (fun y => r (u y)) (fun y => b (u y)) (fun y => h (u y)) :=
  ⟨H.grid.pull a,H.base.pull a,H.depth.pull a⟩

theorem ft : FieldOps A r := H.grid.ft

theorem ar : NatCan A (fun x => (rowIds (b x)).card) :=
  (A.lit 3).add ((A.lit 11).mul H.grid.len)

theorem deg : NatCan A (fun x => degree (b x)) :=
  ((A.lit 6).mul H.base).mul H.base

theorem width : NatCan A (fun x => digitsWidth (b x) (h x)) := (H.deg.mul H.depth).inc

theorem out : NatCan A (fun x => digitsWidth (b x) (h x) + (degree (b x)+1)*h x) :=
  H.width.add (H.deg.inc.mul H.depth)

theorem size : NatCan A (fun x => Outer.size (b x) (h x)) :=
  H.ar.mul (H.deg.inc.mul (H.deg.inc.mul H.width))

theorem imageWidth : NatCan A (fun x => Outer.imageWidth (b x) (h x)) :=
  H.ar.mul (H.deg.inc.mul H.out)

theorem views : NatCan A (fun x => (Start.views (r x)).card) :=
  (A.lit 1).add ((A.lit 2).mul H.ft.size)

theorem checks : NatCan A (fun x => (Start.checks (r x) (b x) (h x)).card) :=
  H.size.add ((A.lit 11).mul H.ft.size)

omit [∀ x, Field (T x)] H in
theorem copy (c : Fin 3) :
    Elem A (fun x => rowIds (b x)) (fun x => Outer.copy (3*b x) c) := by
  apply (A.lit c.val).cong
  intro x
  change c.val = ((Numbering.fin 3).sum (equations.prod (Numbering.fin (3*b x)))).num
    ((ids (3*b x)).symm ((ids (3*b x)) (.inl c)))
  rw [Equiv.symm_apply_apply]; rfl

theorem aux {q : X → Eqn} {i : (x : X) → Fin (3*b x)}
    (hq : Elem A (fun _ => equations) q) (hi : NatCan A (fun x => (i x).val)) :
    Elem A (fun x => rowIds (b x)) (fun x => Outer.aux (3*b x) (q x) (i x)) := by
  have hp := Elem.pair (s:=fun x => Numbering.fin (3*b x)) H.grid.len hq (Elem.ofFin i hi)
  apply ((A.lit 3).add hp.idx).cong
  intro x
  unfold rowIds Outer.aux Numbering.num Numbering.via
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem cell {j : (x : X) → RowId (b x)} {k i : (x : X) → Power (b x)}
    {t : (x : X) → Fin (digitsWidth (b x) (h x))}
    (hj : Elem A (fun x => rowIds (b x)) j)
    (hk : NatCan A (fun x => (k x).val)) (hi : NatCan A (fun x => (i x).val))
    (ht : NatCan A (fun x => (t x).val)) :
    Elem A (fun x => cells (b x) (h x)) (fun x => (j x,k x,i x,t x)) := by
  unfold cells
  apply Elem.pair (H.deg.inc.mul (H.deg.inc.mul H.width)) hj
  apply Elem.pair (H.deg.inc.mul H.width) (Elem.ofFin k hk)
  exact Elem.pair (s:=fun x => Numbering.fin (digitsWidth (b x) (h x))) H.width
    (Elem.ofFin i hi) (Elem.ofFin t ht)

theorem single {c : (x : X) → Cell (b x) (h x)} {j : (x : X) → Fin (Outer.size (b x) (h x))}
    (hc : Elem A (fun x => cells (b x) (h x)) c) (hj : NatCan A (fun x => (j x).val)) :
    Elem A r (fun x => atCell (unit (T x) (b x) (h x) (j x)) (c x)) :=
  ((Test.eq hj hc.idx).iteElem H.ft.one H.ft.zero).cong fun _ => (cell_unit _ _ _).symm

theorem unitVec {j : (x : X) → Fin (Outer.size (b x) (h x))}
    (hj : NatCan A (fun x => (j x).val)) {l : (x : X) → RowId (b x)}
    (hl : Elem A (fun x => rowIds (b x)) l) (k i : (x : X) → Power (b x))
    (hk : NatCan A (fun x => (k x).val)) (hi : NatCan A (fun x => (i x).val)) :
    Vector A r (fun x => unit (T x) (b x) (h x) (j x) (l x) (k x) (i x)) := by
  apply Vector.tab H.width
  intro Y B u t a ht
  exact (H.pull a).single (c:=fun y => (l (u y),k (u y),i (u y),t y)) (j:=fun y => j (u y)) ((H.pull a).cell (k:=fun y => k (u y))
    (i:=fun y => i (u y)) (t:=t) (hl.pull a) (hk.pull a) (hi.pull a) ht) (hj.pull a)

end Shape
end
end HardRank.Start

#print axioms HardRank.Start.Shape.unitVec
