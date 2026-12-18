import UBook
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section

open Finset MvPolynomial
section
variable {T I : Type} [Field T] {b h : ℕ} (E : Address T I b)
    (v : Cube T (3*b)) (t : T)

theorem eval_x (i : Fin (3*b)) :
    evaluate h v t (X i) = (t - coord (3*b) i v)^h := by
  simp [evaluate,specialize,gridPoint,eval₂Hom_X',node]

theorem eval_c (u : T) : evaluate h v t (C u) = u := by
  simp [evaluate,specialize]

theorem eval_vanish (i : Fin (3*b)) :
    evaluate h v t (vanish E.box i) =
      ∏ j, ((t - coord (3*b) i v)^h - E.symbols j) := by
  rw [vanish,map_prod,Address.box,prod_image E.symbols.injective.injOn]
  simp only [map_sub,eval_x,eval_c]

theorem eval_one (i : Fin (3*b)) (u : T) :
    (∏ a ∈ E.box.erase u, evaluate h v t (C ((u-a)⁻¹) * (X i - C a))) =
      ∏ j, if E.symbols j ≠ u then
        (u - E.symbols j)⁻¹ * ((t - coord (3*b) i v)^h - E.symbols j) else 1 := by
  rw [← Finset.filter_ne',prod_filter,Address.box,prod_image E.symbols.injective.injOn]
  simp only [map_mul,map_sub,eval_x,eval_c]

end

variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {b h : X → ℕ}
variable {z : X → Instance} {E : (x : X) → Address (T x) (Fin (z x).vars) (b x)}
namespace Book
variable (H : Book A r b h z E)
include H
variable {v : (x : X) → Cube (T x) (3*b x)} {t : (x : X) → T x}
  (hv : Elem A (fun x => cubes (r x) (3*b x)) v) (ht : Elem A r t)
include hv ht

theorem nodeValue {i : (x : X) → Fin (3*b x)} (hi : NatCan A (fun x => (i x).val)) :
    Elem A r (fun x => (t x - coord (3*b x) (i x) (v x)) ^ h x) :=
  H.ft.pow H.depth (H.ft.sub ht (H.grid.get (i:=i) hv hi))

theorem vanishValue {i : (x : X) → Fin (3*b x)} (hi : NatCan A (fun x => (i x).val)) :
    Elem A r (fun x => evaluate (h x) (v x) (t x) (vanish (E x).box (i x))) := by
  have hh := H.nodeValue (i:=i) hv ht hi
  simp only [eval_vanish]
  apply H.ft.prod H.base
  intro Y B u j a hj
  exact (H.ft.pull a).sub (hh.pull a) (H.sym (j:=j) a hj)

theorem singleFactor {i : (x : X) → Fin (3*b x)} (hi : NatCan A (fun x => (i x).val))
    {w : (x : X) → T x} (hw : Elem A r w) :
    Elem A r (fun x => ∏ a ∈ (E x).box.erase (w x), evaluate (h x) (v x) (t x)
      (C ((w x-a)⁻¹) * (MvPolynomial.X (i x) - C a))) := by
  have hh := H.nodeValue (i:=i) hv ht hi
  simp only [eval_one]
  apply H.ft.prod H.base
  intro Y B u j a hj
  have hs := H.sym (j:=j) a hj
  have g := H.ft.pull a
  have ne : Test B (fun y => (E (u y)).symbols (j y) ≠ w (u y)) := (hs.eq (hw.pull a)).not
  exact ne.iteElem (g.mul (g.inv (g.sub (hw.pull a) hs)) (g.sub (hh.pull a) hs)) g.one

theorem indicatorValue {w : (x : X) → Fin 3 → Fin (z x).vars}
    (hw : Elem A (fun x => triples (z x).vars) w) :
    Elem A r (fun x => evaluate (h x) (v x) (t x)
      (Outer.indicator (E x).box id ((E x).slot (w x)))) := by
  simp only [Outer.indicator,map_prod,id_eq]
  apply H.ft.prod H.grid.len
  intro Y B u i a hi
  have G := H.pull a
  exact G.singleFactor (i:=i) (hv.pull a) (ht.pull a) hi (G.slot (i:=i) (hw.pull a) hi)

theorem selectValue (P : (x : X) → (Fin 3 → Fin (z x).vars) → Prop)
    (hp : ∀ {Y : Type} {B : View Y} {u : Y → X} {w : (y : Y) → Fin 3 → Fin (z (u y)).vars},
      Access A B u → Elem B (fun y => triples (z (u y)).vars) w →
      Test B (fun y => P (u y) (w y))) :
    Elem A r (fun x => evaluate (h x) (v x) (t x) ((E x).select (P x))) := by
  simp only [Address.select,map_sum]
  simp only [Finset.sum_filter]
  apply H.ft.sumEnum (e:=fun x => triples (z x).vars) H.nt
  intro Y B u w a hw
  exact (hp a hw).iteElem ((H.pull a).indicatorValue (hv.pull a) (ht.pull a) hw) (H.ft.zero.pull a)

end Book
end
end HardRank.Start

#print axioms HardRank.Start.Book.vanishValue
#print axioms HardRank.Start.Book.selectValue
