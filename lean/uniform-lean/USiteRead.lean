import UGrid
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section
variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {n : X → ℕ}
namespace Grid
variable (G : Grid A r n) {v : (x : X) → Cube (T x) (n x)}
    {i j : (x : X) → Fin (n x)}
include G

theorem point (hv : Elem A (fun x => cubes (r x) (n x)) v) :
    Elem A (fun x => sites (r x) (n x)) (fun x => pt (v x)) :=
  G.write _ (Elem.pair G.size (Elem.none A (fun x => axes (n x))) hv)

theorem plane (hi : Elem A (fun x => Numbering.fin (n x)) i)
    (hj : Elem A (fun x => Numbering.fin (n x)) j)
    (hv : Elem A (fun x => cubes (r x) (n x)) v) :
    Elem A (fun x => sites (r x) (n x)) (fun x => face (i x) (j x) (v x)) := by
  have hp := G.canon (Elem.pair G.size (G.pair hi hj).some hv)
  apply G.write
  apply hp.cong
  intro x; rw [face_fin]; rfl

theorem coords {p : (x : X) → Site (T x) (n x)}
    (hp : Elem A (fun x => sites (r x) (n x)) p) :
    Elem A (fun x => (axes (n x)).opt) (fun x => (p x).val.1) ∧
    Elem A (fun x => cubes (r x) (n x)) (fun x => (p x).val.2) := by
  have h := G.read hp
  unfold raw at h
  exact Elem.unpair G.size h

variable {l : (x : X) → EdgeId (T x) (n x)} {c : X → Bool}

theorem parse (hl : Elem A (fun x => edges (r x) (n x)) l) :
    Elem A (fun x => Numbering.fin (n x)) (fun x => (l x).1.1) ∧
    Elem A (fun x => Numbering.fin (n x)) (fun x => (l x).1.2) ∧
    Elem A (fun x => cubes (r x) (n x)) (fun x => (l x).2) := by
  unfold edges axes at hl
  obtain ⟨hp,hv⟩ := Elem.unpair G.size hl
  obtain ⟨hi,hj⟩ := Elem.unpair G.len hp
  exact ⟨hi,hj,hv⟩

theorem loc (hl : Elem A (fun x => edges (r x) (n x)) l) (hc : BitCan A c) :
    Elem A (fun x => sites (r x) (n x)) (fun x => Outer.loc (l x) (c x)) := by
  obtain ⟨hi,hj,hv⟩ := G.parse hl
  exact Elem.conditional hc ((hi.eq hj).iteElem (G.point hv) (G.plane hi hi hv)) (G.plane hi hj hv)

end Grid

theorem Grid.which {b : X → ℕ} (G : Grid A r (fun x => 3*b x))
    {l : (x : X) → EdgeId (T x) (3*b x)} {c : X → Bool}
    (hl : Elem A (fun x => edges (r x) (3*b x)) l) (hc : BitCan A c) :
    Elem A (fun x => views (r x)) (fun x => which (l x) (c x)) := by
  obtain ⟨hi,hj,hv⟩ := G.parse hl
  have hle : Test A (fun x => (l x).1.2 ≤ (l x).1.1) := Test.le hj.toFin hi.toFin
  have hk := G.get (i:=fun x => (l x).1.2) hv hj.toFin
  exact Elem.conditional hc (Elem.none A (fun x => Numbering.bool.prod (r x)))
    (Elem.pair G.ft.size hle.decide.asEnum hk).some

end
end HardRank.Start

#print axioms HardRank.Start.Grid.loc
#print axioms HardRank.Start.Grid.which
