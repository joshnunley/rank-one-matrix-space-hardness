import UMeasure
namespace HardRank
open Shortening
open scoped Classical
noncomputable section

variable {X : Type} {A : View X}
  {K : X → Type} [∀ x, Field (K x)] {r : (x : X) → Numbering (K x)}
  {D : (x : X) → Deck (K x)} {d t : X → ℕ}
  {O : (x : X) → Observation (K x) (D x).S.V (Arr (K x) (d x + t x)) (d x) (t x)}

namespace Measured
variable (h : Measured A r D O)
  {i : (x : X) → K x} {n : (x : X) → (D x).Nodes}
  {v : (x : X) → Arr (K x) (d x + t x) × Tag (K x)}
include h

variable [∀ x, Fintype (K x)]
  {j : (x : X) → Network.Compare (K x) (D x).Nodes (D x).Links} {b : X → Bool}

theorem location (hj : Elem A (fun x => ((D x).build (r x) (O x)).edges) j)
    (hb : BitCan A b) :
    Elem A (fun x => ((D x).build (r x) (O x)).sites)
      (fun x => ((D x).build (r x) (O x)).S.code.loc (j x) (b x)) := by
  have hs := h.ops.size
  change Elem A (fun x =>
    ((D x).nodes.prod ((r x).prod (r x))).sum ((D x).links.prod (r x))) j at hj
  refine Can.sumCases (h.prev.nodeCount.mul (hs.mul hs)) hj
    (fun x l => ((D x).build (r x) (O x)).sites.rep
      (((D x).build (r x) (O x)).S.code.loc l (b x))) ?_ ?_
  · intro Y B u w a hw
    obtain ⟨hn,hp⟩ := Elem.unpair ((hs.mul hs).pull a) hw
    obtain ⟨hi,hj⟩ := Elem.unpair (hs.pull a) hp
    exact Elem.pair (hs.pull a) hn (Elem.conditional (hb.pull a) hj hi)
  · intro Y B u w a hw
    obtain ⟨he,hi⟩ := Elem.unpair (hs.pull a) hw
    have hp := h.prev.pull a
    exact Elem.pair (hs.pull a) (Elem.conditional (hb.pull a) (hp.canDst he) (hp.canSrc he)) hi

theorem value (hj : Elem A (fun x => ((D x).build (r x) (O x)).edges) j)
    (hb : BitCan A b) (hv : Vector A r (fun x => joinCoord (K x) (d x + t x) 4 (v x))) :
    Label A r (fun x => (D x).build (r x) (O x))
      (fun x => ((D x).build (r x) (O x)).S.code.output (j x) (b x) (v x)) := by
  have hs := h.ops.size
  change Elem A (fun x =>
    ((D x).nodes.prod ((r x).prod (r x))).sum ((D x).links.prod (r x))) j at hj
  let val := fun (x : X) (l : Network.Compare (K x) (D x).Nodes (D x).Links) (c : Bool) =>
    (r x).vec (joinCoord (K x) (d x + t x) 4
      (((D x).build (r x) (O x)).S.code.output l c (v x)))
  refine Can.sumCases (h.prev.nodeCount.mul (hs.mul hs)) hj (fun x l => val x l (b x)) ?_ ?_
  · intro Y B u w a hw
    obtain ⟨hn,hp⟩ := Elem.unpair ((hs.mul hs).pull a) hw
    obtain ⟨hi,hj⟩ := Elem.unpair (hs.pull a) hp
    have f := h.pull a
    obtain ⟨hl,hr⟩ := (f.readMap hn hi).comparison (f.readMap hn hj) f.ops
    exact Can.bitCases (hb.pull a) (fun y c => val (u y) (.inl (w y)) c)
      (hl.apply (v:=fun y => v (u y)) (hv.pull a))
      (hr.apply (v:=fun y => v (u y)) (hv.pull a))
  · intro Y B u w a hw
    obtain ⟨he,hi⟩ := Elem.unpair (hs.pull a) hw
    exact Can.bitCases (hb.pull a) (fun y c => val (u y) (.inr (w y)) c)
      ((h.pull a).shortMap he hi (hv.pull a)) (hv.pull a)

theorem build : Readable A r (fun x => (D x).build (r x) (O x)) := by
  have hs := h.ops.size
  have hn := h.prev.nodeCount
  refine ⟨hn.mul hs,(hn.mul (hs.mul hs)).add (h.prev.linkCount.mul hs),
    (hn.mul hs).mul (A.lit 2),h.width.add (A.lit 4),?_,?_,?_,?_,?_⟩
  · intro Y B u j b a hj hb
    exact (h.pull a).location (j:=j) hj hb
  · intro Y B u j b v a hj hb hv
    exact (h.pull a).value (j:=j) (v:=v) hj hb hv
  · intro Y B u p a hp
    exact (Elem.unpair (r:=fun y => (D (u y)).nodes.prod (r (u y))) (s:=fun _ => Numbering.bool)
      (v:=p) (B.lit 2) hp).1
  · intro Y B u p v a hp hv
    obtain ⟨hz,hb⟩ := Elem.unpair (r:=fun y => (D (u y)).nodes.prod (r (u y)))
      (s:=fun _ => Numbering.bool) (v:=p) (B.lit 2) hp
    obtain ⟨hn,hi⟩ := Elem.unpair (hs.pull a) hz
    exact (h.pull a).canTag (v:=v) hn hi hb.asBit hv
  · intro Y B u p z a hp hz
    obtain ⟨hw,hb⟩ := Elem.unpair (r:=fun y => (D (u y)).nodes.prod (r (u y)))
      (s:=fun _ => Numbering.bool) (v:=p) (B.lit 2) hp
    obtain ⟨hn,hi⟩ := Elem.unpair (hs.pull a) hw
    exact (h.pull a).canGuard hn hi hb.asBit hz

end Measured

theorem feasible {q : X → ℕ} [∀ x, Fintype (K x)] [∀ x, CharP (K x) (q x)]
    (k : FieldOps A r) : Feasible A r (fun x => concrete (r x) (q x)) := by
  intro Y B u d t W a hd ht hw hpos hp hr
  let O (y : Y) := (W y).observe (hw y) (hpos y) (hp y)
  have hm : Measured B (fun y => r (u y)) W O := by
    refine ⟨k.pull a,hr,hd.add ht,?_⟩
    intro Z C v i g hi
    exact can_observe (D:=fun z => W (v z)) (q:=fun z => q (u (v z)))
      (k.pull (a.trans g)) (hd.pull g) (ht.pull g)
      (fun z => hw (v z)) (fun z => hpos (v z)) (fun z => hp (v z)) hi
  have e : (fun y => (concrete (r (u y)) (q (u y))).step (W y) (d y) (t y)) =
      (fun y => (W y).build (r (u y)) (O y)) := by
    funext y
    simp only [concrete,dif_pos (show (W y).d = d y + t y + t y ∧ 0 < d y ∧
      d y + t y + t y ≤ q (u y) from ⟨hw y,hpos y,hp y⟩)]
    rfl
  rw [e]; exact hm.build

theorem advance : Advance := by
  intro q _ hq
  refine ⟨fun z => concrete (residue (q z)) (q z),?_⟩
  intro Y B u d t W a
  exact feasible (q:=q) (prime_ops hq) (W:=W) a

theorem main_of_start (init : ∀ a, 1 ≤ a → AtStart a) : Original := main_of_steps init advance

end
end HardRank
#print axioms HardRank.Measured.build
#print axioms HardRank.advance
#print axioms HardRank.main_of_start
