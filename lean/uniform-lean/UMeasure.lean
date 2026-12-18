import UWireVal
namespace HardRank
open Shortening
open scoped Classical
noncomputable section

variable {X : Type} {A : View X}
  {K : X → Type} [∀ x, Field (K x)] {r : (x : X) → Numbering (K x)}
  {D : (x : X) → Deck (K x)} {d t : X → ℕ}
  {O : (x : X) → Observation (K x) (D x).S.V (Arr (K x) (d x + t x)) (d x) (t x)}

structure Measured (A : View X) (r : (x : X) → Numbering (K x)) (D : (x : X) → Deck (K x))
    (O : (x : X) → Observation (K x) (D x).S.V (Arr (K x) (d x + t x)) (d x) (t x)) : Prop where
  ops : FieldOps A r
  prev : Readable A r D
  width : NatCan A (fun x => d x + t x)
  see : ∀ {Y : Type} {B : View Y} {u : Y → X} {a : (y : Y) → K (u y)}, Access A B u →
    Elem B (fun y => r (u y)) a →
    MapCan B (fun y => r (u y)) (fun y => (D (u y)).coord)
      (fun y => LinearEquiv.refl (K (u y)) (Arr (K (u y)) (d (u y)+t (u y))))
      (fun y => (O (u y)).see (a y))

namespace Measured
variable (h : Measured A r D O)
  {i : (x : X) → K x} {n : (x : X) → (D x).Nodes}
  {v : (x : X) → Arr (K x) (d x + t x) × Tag (K x)}
include h

theorem pull {Y : Type} {B : View Y} {u : Y → X} (a : Access A B u) :
    Measured B (fun y => r (u y)) (fun y => D (u y)) (fun y => O (u y)) :=
  ⟨h.ops.pull a,h.prev.pull a,h.width.pull a,fun b => h.see (a.trans b)⟩

theorem readMap (hn : Elem A (fun x => (D x).nodes) n) (hi : Elem A r i) :
    MapCan A r (fun x => (D x).coord) (fun x => joinCoord (K x) (d x + t x) 4)
      (fun x => (O x).read ((D x).plan.net.tag (n x)) (i x)) := by
  refine ⟨h.prev.nd,h.width.add (A.lit 4),?_⟩
  intro Y B u w a hw
  apply Vector.join (h.width.pull a) (B.lit 4)
  · exact (h.see a (hi.pull a)).apply (v:=w) hw
  · exact (h.prev.tagMap h.ops hn).eval (v:=w) a hw

theorem shortMap {l : (x : X) → (D x).Links} (hl : Elem A (fun x => (D x).links) l)
    (hi : Elem A r i) (hv : Vector A r (fun x => joinCoord (K x) (d x + t x) 4 (v x))) :
    Vector A r (fun x => joinCoord (K x) (d x + t x) 4
      ((D x).plan.net.short (O x) (l x) (i x) (v x))) := by
  obtain ⟨h1,h2⟩ := Vector.split h.width (A.lit 4) hv
  have hd := h.prev.netDelta h.ops hl h2
  have hc := (h.see (u:=fun x => x) (Access.refl A) hi).apply
    (v:=fun x => (D x).plan.net.delta (l x) (v x).2) hd
  apply Vector.join h.width (A.lit 4)
  · exact h.ops.vadd h.width h1 hc
  · exact h.ops.vzero (A.lit 4)

theorem canTag (hn : Elem A (fun x => (D x).nodes) n) (hi : Elem A r i)
    {b : X → Bool} (hb : BitCan A b)
    (hv : Vector A r (fun x => joinCoord (K x) (d x + t x) 4 (v x))) :
    Vector A r (fun x => (D x).newTag (O x) ((n x,i x),b x) (v x)) := by
  obtain ⟨h1,h2⟩ := Vector.split h.width (A.lit 4) hv
  have hl := (h.see (u:=fun x => x) (Access.refl A) hi).lift h.ops
  have ht := ((h.prev.tagMap h.ops hn).compose hl).apply (v:=fun x => (v x).1) h1
  exact Can.bitCases hb (fun x c => (r x).vec ((D x).newTag (O x) ((n x,i x),c) (v x)))
    (h.ops.vsub (A.lit 4) h2 ht) h2

theorem canGuard (hn : Elem A (fun x => (D x).nodes) n) (hi : Elem A r i)
    {b : X → Bool} (hb : BitCan A b) {z : (x : X) → Tag (K x)} (hz : Vector A r z) :
    Test A (fun x => (D x).newGuard (O x) ((n x,i x),b x) (z x)) := by
  have hl := (h.see (u:=fun x => x) (Access.refl A) hi).ker h.ops
  have ht := (((h.prev.tagMap h.ops hn).compose hl).out h.ops).apply (v:=z) hz
  have he := Vector.eq (A.lit 4) ht (h.ops.vzero (A.lit 4))
  apply Test.of_decide
  refine Can.bitCases hb
    (fun x c => V.bit (decide ((D x).newGuard (O x) ((n x,i x),c) (z x)))) ?_ ?_
  · exact Test.can (P:=fun x => (D x).newGuard (O x) ((n x,i x),false) (z x)) he
  · exact Test.can (P:=fun x => (D x).newGuard (O x) ((n x,i x),true) (z x))
      (h.prev.netGuard hn hz)

end Measured
end
end HardRank
#print axioms HardRank.Measured.readMap
#print axioms HardRank.Measured.canGuard
