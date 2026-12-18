import UFrameTag
namespace HardRank
open Shortening Transport TableCode CrossField
open scoped Classical
noncomputable section
namespace Frame
variable {X : Type} {A : View X}
    {T Q : X → Type} [∀ x, Field (T x)] [∀ x, Field (Q x)]
    {r : (x : X) → Numbering (T x)} {s : (x : X) → Numbering (Q x)}
    {W : (x : X) → Frame (T x) (Q x)}
namespace Visible
variable (h : Visible A r s W)
include h

theorem sends {z : (x : X) → (W x).Z} {v : (x : X) → (W x).Values}
    (hz : Elem A (fun x => (W x).views) z) (hv : Stored A s W v) :
    Stored A s W (fun x => (W x).send (z x) (v x)) := by
  apply Can.listing (i:=fun x => (W x).cells) h.nc
  intro Y B u slot a hl
  let f := fun (y : Y) (p : (W (u y)).Slots) =>
    (s (u y)).rep ((W (u y)).send (z (u y)) (v (u y)) p)
  unfold Frame.cells at hl
  refine Can.sumCases (h.n.pull a) hl f ?_ ?_
  · intro Z C t j b _; exact h.fq.zero.pull (a.trans b)
  intro Z C t pair b hb
  let c := a.trans b
  obtain ⟨hr,_⟩ := Elem.unpair (h.n.inc.pull c) hb
  unfold Frame.rows at hr
  refine Can.sumCases ((h.nz.mul h.m).pull c) hr
    (fun w p => f (t w) (.inr (p,(pair w).2))) ?_ ?_
  · intro R E w k d hk
    have g := c.trans d
    have hj := (Elem.unpair (h.m.pull g) hk).2
    have ht : Elem E (fun y => (W (u (t (w y)))).rows)
        (fun y => .inl (z (u (t (w y))),(k y).2)) := by
      unfold Frame.rows
      exact Elem.inl _ (Elem.pair (h.m.pull g) (hz.pull g) hj)
    exact (hv.pull g).read (h.n.pull g) ht (fun _ => Fin.last _) (h.n.pull g)
  · intro R E w p d hp; exact h.fq.zero.pull (c.trans d)

theorem readable [∀ x, Fintype (Q x)] : Readable A s (fun x => (W x).deck) := by
  refine ⟨h.ni,h.nj,h.ni.mul h.ng,h.nc,?_,?_,?_,?_,?_⟩
  · intro Y B u j b a hj hb
    exact h.loc (j:=j) a hj hb
  · intro Y B u j b v a hj hb hv
    exact (h.pull a).sends (v:=v) (h.which (j:=j) a hj hb) hv
  · intro Y B u p a hp
    exact (Elem.unpair (r:=fun y => (W (u y)).sites) (s:=fun y => (W (u y)).rules)
      (v:=p) (h.ng.pull a) hp).1
  · intro Y B u p v a hp hv
    have hg := (Elem.unpair (r:=fun y => (W (u y)).sites) (s:=fun y => (W (u y)).rules)
      (v:=p) (h.ng.pull a) hp).2
    exact (h.pull a).tags (v:=v) hg hv
  · intro Y B u p z a hp hz
    obtain ⟨hi,hg⟩ := Elem.unpair (r:=fun y => (W (u y)).sites) (s:=fun y => (W (u y)).rules)
      (v:=p) (h.ng.pull a) hp
    exact (h.pull a).guards hi hg hz

end Visible
end Frame
end
end HardRank

#print axioms HardRank.Frame.Visible.readable
