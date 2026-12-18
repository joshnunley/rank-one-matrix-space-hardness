import UWireEnd

namespace HardRank.Readable
open Shortening
open scoped Classical
noncomputable section
variable {X : Type} {A : View X}
  {K : X → Type} [∀ x, Field (K x)] {r : (x : X) → Numbering (K x)}
  {D : (x : X) → Deck (K x)}
  (h : Readable A r D)
  {n : (x : X) → (D x).Nodes} {e : (x : X) → (D x).Links}

include h

theorem outputMap {j : (x : X) → (D x).S.J} {b : X → Bool}
    (hj : Elem A (fun x => (D x).edges) j) (hb : BitCan A b) :
    MapCan A r (fun x => (D x).coord) (fun x => (D x).coord)
      (fun x => (D x).S.code.output (j x) (b x)) := by
  refine ⟨h.nd,h.nd,?_⟩
  intro Y B u v a hv
  exact h.output (v:=v) a (hj.pull a) (hb.pull a) hv

theorem netTag (k : FieldOps A r) (hn : Elem A (fun x => (D x).nodes) n)
    {v : (x : X) → (D x).S.V} (hv : Label A r D v) :
    Vector A r (fun x => (D x).plan.net.tag (n x) (v x)) := by
  have hz := k.vzero (A.lit 4)
  refine h.nodeCases hn (fun x w => (r x).vec ((D x).plan.net.tag w (v x))) ?_ ?_ ?_ ?_
  · intro Y B u i a hi; exact hz.pull a
  · intro Y B u p a hp; exact h.tag (v:=fun y => v (u y)) a hp (Vector.pull hv a)
  · intro Y B u j b i a; exact hz.pull a
  · intro Y B u j b i a hj hb hi
    have ht := (Factor.can_steps (k.pull a) ((h.pull a).outputMap hj hb) hi).2
      (fun y => v (u y)) (Vector.pull hv a)
    exact Vector.tab (B.lit 4) (fun y _ => ((D (u y)).plan.seq (j y) (b y) (i y)).form (v (u y)))
      (fun _ g _ => ht.pull g)

theorem tagMap (k : FieldOps A r) (hn : Elem A (fun x => (D x).nodes) n) :
    MapCan A r (fun x => (D x).coord) (fun x => LinearEquiv.refl (K x) (Tag (K x)))
      (fun x => (D x).plan.net.tag (n x)) := by
  refine ⟨h.nd,A.lit 4,?_⟩
  intro Y B u v a hv
  exact (h.pull a).netTag (v:=v) (k.pull a) (hn.pull a) hv

theorem netGuard (hn : Elem A (fun x => (D x).nodes) n)
    {z : (x : X) → Tag (K x)} (hz : Vector A r z) :
    Test A (fun x => (D x).plan.net.guard (n x) (z x)) := by
  apply Test.of_decide
  refine h.nodeCases hn (fun x w => V.bit (decide ((D x).plan.net.guard w (z x)))) ?_ ?_ ?_ ?_
  · intro Y B u i a hi
    exact BitCan.cong (BitCan.lit B true) fun _ => by symm; apply decide_eq_true; exact trivial
  · intro Y B u p a hp; exact (h.guard a hp (hz.pull a)).can
  · intro Y B u j b i a
    exact BitCan.cong (BitCan.lit B true) fun _ => by symm; apply decide_eq_true; exact trivial
  · intro Y B u j b i a hj hb hi
    exact BitCan.cong (BitCan.lit B true) fun _ => by symm; apply decide_eq_true; exact trivial

theorem netDelta (k : FieldOps A r) (he : Elem A (fun x => (D x).links) e)
    {z : (x : X) → Tag (K x)} (hz : Vector A r z) :
    Label A r D (fun x => (D x).plan.net.delta (e x) (z x)) := by
  have h0 : Label A r D (fun _ => 0) := by
    unfold Label
    simp only [map_zero]
    exact k.vzero h.nd
  refine h.linkCases he (fun x l => (r x).vec
    ((D x).coord ((D x).plan.net.delta l (z x)))) ?_ ?_ ?_ ?_
  · intro Y B u p a hp; exact Vector.pull h0 a
  · intro Y B u j a hj; exact Vector.pull h0 a
  · intro Y B u j b a hj hb; exact Vector.pull h0 a
  · intro Y B u j b i c a hj hb hi hc
    refine Can.bitCases hc (fun y d => (r (u y)).vec ((D (u y)).coord
      ((D (u y)).plan.net.delta (.inr (j y,b y,some (i y,d))) (z (u y))))) (Vector.pull h0 a) ?_
    have ht := (Factor.can_steps (k.pull a) ((h.pull a).outputMap hj hb) hi).1
    have hs := (hz.pull a).get (fun _ => 0) (B.lit 0)
    exact Vector.cong ((k.pull a).smul (h.nd.pull a) hs ht) fun y =>
      (map_smul (D (u y)).coord (z (u y) 0) ((D (u y)).plan.seq (j y) (b y) (i y)).add).symm

end
end HardRank.Readable

#print axioms HardRank.Readable.netGuard
#print axioms HardRank.Readable.netDelta
