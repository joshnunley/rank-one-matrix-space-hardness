import UEnumerate
import UProblem
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section

def clauses (z : Instance) : ClauseSet (Fin z.vars) :=
  fun i j k a b c => z.clauses (i,j,k,a,b,c) = true

def triples (n : ℕ) : Numbering (Fin 3 → Fin n) :=
  let e := Numbering.fin n
  (e.prod (e.prod e)).via {
    toFun f := (f 0,f 1,f 2)
    invFun w := ![w.1,w.2.1,w.2.2]
    left_inv := by intro f; funext i; fin_cases i <;> rfl
    right_inv := by intro w; rfl }

variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {b h : X → ℕ}
variable {z : X → Instance} {E : (x : X) → Address (T x) (Fin (z x).vars) (b x)}

structure Book (A : View X) (r : (x : X) → Numbering (T x)) (b h : X → ℕ) (z : X → Instance)
    (E : (x : X) → Address (T x) (Fin (z x).vars) (b x)) : Prop extends Shape A r b h where
  input : Can A (fun x => source (z x))
  pos : ∀ x, (E x).pos = finProdFinEquiv
  sym : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → Fin (b (u y))},
    Access A B u → NatCan B (fun y => (j y).val) →
    Elem B (fun y => r (u y)) (fun y => (E (u y)).symbols (j y))
  digits : ∀ {Y : Type} {B : View Y} {u : Y → X}
    {v : (y : Y) → Fin (z (u y)).vars} {j : (y : Y) → Fin (b (u y))},
    Access A B u → NatCan B (fun y => (v y).val) → NatCan B (fun y => (j y).val) →
    NatCan B (fun y => ((E (u y)).word (v y) (j y)).val)

namespace Book
variable (H : Book A r b h z E)
include H

theorem pull {Y : Type} {B : View Y} {u : Y → X} (a : Access A B u) :
    Book B (fun y => r (u y)) (fun y => b (u y)) (fun y => h (u y))
      (fun y => z (u y)) (fun y => E (u y)) where
  toShape := H.toShape.pull a
  input := H.input.pull a
  pos y := H.pos (u y)
  sym b := H.sym (a.trans b)
  digits b := H.digits (a.trans b)

theorem nv : NatCan A (fun x => (z x).vars) := H.input.left
theorem nt : NatCan A (fun x => (triples (z x).vars).card) := H.nv.mul (H.nv.mul H.nv)

theorem coords {v : (x : X) → Fin 3 → Fin (z x).vars}
    (hv : Elem A (fun x => triples (z x).vars) v) :
    Vector A (fun x => Numbering.fin (z x).vars) v := by
  let e := fun x => Numbering.fin (z x).vars
  have ht : Elem A (fun x => (e x).prod ((e x).prod (e x)))
      (fun x => (v x 0,v x 1,v x 2)) := hv
  obtain ⟨h1,h23⟩ := Elem.unpair (H.nv.mul H.nv) ht
  obtain ⟨h2,h3⟩ := Elem.unpair H.nv h23
  apply Vector.fixed
  intro j; fin_cases j
  · exact h1
  · exact h2
  · exact h3

theorem position {i : (x : X) → Fin (3*b x)} (hi : NatCan A (fun x => (i x).val)) :
    NatCan A (fun x => ((E x).pos.symm (i x)).1.val) ∧
    NatCan A (fun x => ((E x).pos.symm (i x)).2.val) := by
  simp only [H.pos]
  exact H.base.unpair (m:=fun _ => 3) i hi

theorem slot {v : (x : X) → Fin 3 → Fin (z x).vars}
    (hv : Elem A (fun x => triples (z x).vars) v)
    {i : (x : X) → Fin (3*b x)} (hi : NatCan A (fun x => (i x).val)) :
    Elem A r (fun x => (E x).slot (v x) (i x)) := by
  obtain ⟨hc,hd⟩ := H.position (i:=i) hi
  let w := fun x => v x ((E x).pos.symm (i x)).1
  let j := fun x => ((E x).pos.symm (i x)).2
  have hw : NatCan A (fun x => (w x).val) :=
    ((H.coords hv).get (fun x => ((E x).pos.symm (i x)).1) hc).toFin
  exact H.sym (u:=fun x => x) (j:=fun x => (E x).word (w x) (j x))
    (Access.refl A) (H.digits (u:=fun x => x) (v:=w) (j:=j) (Access.refl A) hw hd)

theorem diag {v : (x : X) → Fin 3 → Fin (z x).vars}
    (hv : Elem A (fun x => triples (z x).vars) v) : Test A (fun x => Outer.diag (v x)) := by
  have hc := H.coords hv
  have h0 := hc.get (fun _ => 0) (A.lit 0)
  exact (h0.eq (hc.get (fun _ => 1) (A.lit 1))).and (h0.eq (hc.get (fun _ => 2) (A.lit 2)))

theorem uses (s t u : Bool) {v : (x : X) → Fin 3 → Fin (z x).vars}
    (hv : Elem A (fun x => triples (z x).vars) v) :
    Test A (fun x => Outer.uses (clauses (z x)) s t u (v x)) := by
  have hc := H.coords hv
  let e := fun x => Numbering.fin (z x).vars
  let o := Numbering.bool
  let i := fun x => (v x 0,v x 1,v x 2,s,t,u)
  let order := fun x => (e x).prod ((e x).prod ((e x).prod (o.prod (o.prod o))))
  have hi : Elem A order i := by
    have ht := H.nv.mul (A.lit 8)
    apply Elem.pair (H.nv.mul ht) (hc.get (fun _ => 0) (A.lit 0))
    apply Elem.pair ht (hc.get (fun _ => 1) (A.lit 1))
    apply Elem.pair (A.lit 8) (hc.get (fun _ => 2) (A.lit 2))
    exact Elem.const A _ (s,t,u)
  have hbit : BitCan A (fun x => (z x).clauses (i x)) := by
    apply (Can.drop (l:=fun x => feed (z x)) H.input.right hi.idx).left.cong
    intro x
    change (V.list ((feed (z x)).drop (bitOrder (z x).vars (i x)).val)).left = _
    simp only [feed,flatten,List.map_ofFn,V.tab_get,Function.comp_apply,Equiv.symm_apply_apply]
  exact hbit.test

end Book
end
end HardRank.Start

#print axioms HardRank.Start.Book.slot
#print axioms HardRank.Start.Book.uses
