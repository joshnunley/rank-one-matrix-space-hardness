import USeed
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section
variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {n : X → ℕ}

structure Grid (A : View X) (r : (x : X) → Numbering (T x)) (n : X → ℕ) : Prop where
  ft : FieldOps A r
  len : NatCan A n
  size : NatCan A (fun x => (r x).card ^ n x)

namespace Grid
variable (G : Grid A r n) {v : (x : X) → Cube (T x) (n x)}
    {i j : (x : X) → Fin (n x)}
include G

theorem pull {Y : Type} {B : View Y} {u : Y → X} (a : Access A B u) :
    Grid B (fun y => r (u y)) (fun y => n (u y)) :=
  ⟨G.ft.pull a,G.len.pull a,G.size.pull a⟩

theorem nt : NatCan A (fun x => (axes (n x)).card) := G.len.mul G.len
theorem nr : NatCan A (fun x => (raw (r x) (n x)).card) := ((A.lit 1).add G.nt).mul G.size
theorem ne : NatCan A (fun x => (edges (r x) (n x)).card) := G.nt.mul G.size

theorem unpack (hv : Elem A (fun x => cubes (r x) (n x)) v) :
    Vector A r (fun x => cubeCoord (v x)) := Elem.asVector G.ft.size G.len G.size.size hv

theorem get (hv : Elem A (fun x => cubes (r x) (n x)) v) (hi : NatCan A (fun x => (i x).val)) :
    Elem A r (fun x => coord (n x) (i x) (v x)) :=
  (G.unpack hv).get i hi

theorem erase (hv : Elem A (fun x => cubes (r x) (n x)) v) (hi : NatCan A (fun x => (i x).val)) :
    Elem A (fun x => cubes (r x) (n x)) (fun x => setCoord (n x) (i x) 0 (v x)) := by
  apply Vector.asElem (v:=fun x => cubeCoord (setCoord (n x) (i x) 0 (v x)))
    G.ft.size G.len G.size.size
  apply Vector.tab G.len
  intro Y B u j a hj
  have he := Test.eq hj (hi.pull a)
  have ht := ((G.unpack hv).pull a).get j hj
  apply (he.iteElem (G.ft.zero.pull a) ht).cong
  intro y
  unfold cubeCoord
  by_cases h : (j y).val = (i (u y)).val
  · rw [if_pos h,h,coord_set (i (u y)).isLt]
  · rw [if_neg h,coord_other h]

theorem pair (hi : Elem A (fun x => Numbering.fin (n x)) i)
    (hj : Elem A (fun x => Numbering.fin (n x)) j) :
    Elem A (fun x => axes (n x)) (fun x => (i x,j x)) :=
  Elem.pair G.len hi hj

theorem rounded (hi : Elem A (fun x => Numbering.fin (n x)) i)
    (hj : Elem A (fun x => Numbering.fin (n x)) j) :
    Elem A (fun x => axes (n x)) (fun x => (min (i x) (j x),max (i x) (j x))) := by
  have he : Test A (fun x => i x ≤ j x) := Test.le hi.toFin hj.toFin
  exact G.pair ((he.iteElem hi hj).cong fun _ => (min_def _ _).symm)
    ((he.iteElem hj hi).cong fun _ => (max_def _ _).symm)

theorem canon {p : (x : X) → Raw (T x) (n x)} (hp : Elem A (fun x => raw (r x) (n x)) p) :
    Elem A (fun x => raw (r x) (n x)) (fun x => canonical (p x)) := by
  unfold raw at hp
  obtain ⟨ha,hv⟩ := Elem.unpair G.size hp
  refine Can.optCases ha (fun x a => (raw (r x) (n x)).rep (canonical (a,(p x).2))) ?_ ?_
  · exact Elem.pair G.size (Elem.none A (fun x => axes (n x))) hv
  intro Y B u ij g h
  have H := G.pull g
  unfold axes at h
  obtain ⟨hi,hj⟩ := Elem.unpair H.len h
  have h1 := H.erase (i:=fun y => (ij y).2) (hv.pull g) hj.toFin
  have h2 := H.erase (i:=fun y => (ij y).1) h1 hi.toFin
  exact Elem.pair H.size (H.rounded hi hj).some h2

theorem chosen : Selectors A (fun x => (raw (r x) (n x)).inSet (Set.range canonical)) := by
  intro Y B u j a hj
  let w := fun y => raw (r (u y)) (n (u y))
  have hw := Elem.unindex w j hj
  refine Test.existsEnum (r:=w) (G.nr.pull a)
    (fun y v => canonical v = (w y).ix.symm (j y)) ?_
  intro Z C t v b hv
  exact ((G.pull (a.trans b)).canon hv).eq (hw.pull b)

theorem ns : NatCan A (fun x => (sites (r x) (n x)).card) := Selectors.size G.chosen G.nr

theorem read {p : (x : X) → Site (T x) (n x)} (hp : Elem A (fun x => sites (r x) (n x)) p) :
    Elem A (fun x => raw (r x) (n x)) (fun x => (p x).val) :=
  Elem.drop (v:=p) G.chosen G.nr hp

theorem write (p : (x : X) → Site (T x) (n x))
    (hp : Elem A (fun x => raw (r x) (n x)) (fun x => (p x).val)) :
    Elem A (fun x => sites (r x) (n x)) p :=
  Elem.keep (v:=p) G.chosen hp

end Grid
end
end HardRank.Start

#print axioms HardRank.Start.Grid.chosen
#print axioms HardRank.Start.Grid.read
