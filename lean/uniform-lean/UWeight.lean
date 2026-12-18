import UExpr
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section
variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {b h : X → ℕ}
variable {z : X → Instance} {E : (x : X) → Address (T x) (Fin (z x).vars) (b x)}
namespace Book
variable (H : Book A r b h z E)
include H

variable {j : (x : X) → Fin (Outer.size (b x) (h x))} (hj : NatCan A (fun x => (j x).val))
include hj

theorem pointValue {l : (x : X) → RowId (b x)} (hl : Elem A (fun x => rowIds (b x)) l)
    {t : (x : X) → T x} (ht : Elem A r t) :
    Elem A r (fun x => Polynomial.evalRingHom (t x)
      (Outer.pointValue (unit (T x) (b x) (h x) (j x)) (l x))) := by
  have hf := H.unitVec (j:=j) hj hl (fun _ => 0) (fun _ => 0) (A.lit 0) (A.lit 0)
  exact (H.ft.series H.width ht hf).cong fun x =>
    (unroll_eval (Nat.succ_pos _) _ _).symm

theorem readFour {v : (x : X) → Cube (T x) (3*b x)}
    (hv : Elem A (fun x => cubes (r x) (3*b x)) v) {q : (x : X) → Eqn × T x}
    (hq : Elem A (fun x => equations.prod (r x)) q) :
    Vector A r (fun x => four (E x) (h x) (v x) (q x) (unit (T x) (b x) (h x) (j x))) := by
  obtain ⟨he,ht⟩ := Elem.unpair H.ft.size hq
  apply Vector.fixed
  intro k; fin_cases k
  · exact H.pointValue (j:=j) hj (Shape.copy (A:=A) (b:=b) 0) ht
  · exact H.pointValue (j:=j) hj (Shape.copy (A:=A) (b:=b) 1) ht
  · exact H.pointValue (j:=j) hj (Shape.copy (A:=A) (b:=b) 2) ht
  · change Elem A r (fun x => four (E x) (h x) (v x) (q x)
      (unit (T x) (b x) (h x) (j x)) 3)
    simp only [fourth]
    apply H.ft.sum H.grid.len
    intro Y B u i a hi
    have G := H.pull a
    have hx := G.vanishValue (i:=i) (hv.pull a) (ht.pull a) hi
    have hy := G.pointValue (j:=fun y => j (u y)) (hj.pull a)
      (G.aux (i:=i) (he.pull a) hi) (ht.pull a)
    exact G.ft.mul hx hy

variable {p : (x : X) → Site (T x) (3*b x)} (hp : Elem A (fun x => sites (r x) (3*b x)) p)
include hp

theorem measureUnit {l : (x : X) → Check (T x) (b x) (h x)}
    (hl : Elem A (fun x => checks (r x) (b x) (h x)) l) :
    Vector A r (fun x => measure (E x) (h x) (p x) (l x)
      (unit (T x) (b x) (h x) (j x))) := by
  unfold checks at hl
  refine Can.sumCases H.size hl (fun x d => (r x).vec (measure (E x) (h x) (p x) d
    (unit (T x) (b x) (h x) (j x)))) ?_ ?_
  · intro Y B u c a hc
    have h1 := (H.pull a).single (j:=fun y => j (u y)) hc (hj.pull a)
    exact Vector.fixed (fun y (_ : Fin 4) =>
      atCell (unit (T (u y)) (b (u y)) (h (u y)) (j (u y))) (c y)) (fun _ => h1)
  intro Y B u q a hq
  exact (H.pull a).readFour (j:=fun y => j (u y)) (hj.pull a)
    ((H.grid.coords hp).2.pull a) hq

theorem weight {l : (x : X) → FormId (T x) (b x) (h x)}
    (hl : Elem A (fun x => ((views (r x)).prod (Numbering.fin (imageWidth (b x) (h x)))).sum
      ((checks (r x) (b x) (h x)).prod (Numbering.fin 4))) l) :
    Elem A r (fun x => form (E x) (h x) (p x) (l x) (unit (T x) (b x) (h x) (j x))) := by
  refine Can.sumCases (H.views.mul H.imageWidth) hl (fun x f => (r x).rep
    (form (E x) (h x) (p x) f (unit (T x) (b x) (h x) (j x)))) ?_ ?_
  · intro Y B u zk a hzk
    obtain ⟨hz,hk⟩ := Elem.unpair (H.imageWidth.pull a) hzk
    exact (H.pull a).component (j:=fun y => j (u y)) (d:=fun y => (zk y).2)
      (hj.pull a) hz hk.toFin
  intro Y B u pk a hpk
  obtain ⟨hl,hk⟩ := Elem.unpair (A:=B) (B.lit 4) hpk
  have ht := (H.pull a).measureUnit (j:=fun y => j (u y)) (hj.pull a) (hp.pull a) hl
  exact ht.get (fun y => (pk y).2) hk.toFin

end Book
end
end HardRank.Start

#print axioms HardRank.Start.Book.weight
