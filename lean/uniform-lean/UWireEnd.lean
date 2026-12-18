import UWires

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

omit h in
theorem baseCan {i : (x : X) → (D x).S.I}
    (hi : Elem A (fun x => (D x).sites) i) :
    Elem A (fun x => (D x).nodes) (fun x => Plan.base (i x)) := by
  unfold Deck.nodes Plan.base
  apply Elem.inl
  exact Elem.inl _ hi

theorem gateCan {p : (x : X) → (D x).S.P}
    (hp : Elem A (fun x => (D x).gates) p) :
    Elem A (fun x => (D x).nodes) (fun x => Plan.gate (p x)) := by
  unfold Deck.nodes Plan.gate
  apply Elem.inl
  exact Elem.inr (r:=fun x => (D x).sites) h.ni hp

variable {j : (x : X) → (D x).S.J} {b : X → Bool}

theorem stateCan (hj : Elem A (fun x => (D x).edges) j) (hb : BitCan A b)
    (i : (x : X) → Fin ((D x).d+1)) (hi : NatCan A (fun x => (i x).val)) :
    Elem A (fun x => (D x).nodes) (fun x => Plan.state (j x) (b x) (i x)) := by
  unfold Deck.nodes Plan.state
  apply Elem.inr (h.ni.add h.np)
  apply Elem.pair ((A.lit 2).mul (h.nd.inc.add h.nd)) hj
  apply Elem.pair (h.nd.inc.add h.nd) hb.asEnum
  exact Elem.inl _ (Elem.ofFin i hi)

theorem augCan (hj : Elem A (fun x => (D x).edges) j) (hb : BitCan A b)
    (i : (x : X) → Fin (D x).d) (hi : NatCan A (fun x => (i x).val)) :
    Elem A (fun x => (D x).nodes) (fun x => Plan.aug (j x) (b x) (i x)) := by
  unfold Deck.nodes Plan.aug
  apply Elem.inr (h.ni.add h.np)
  apply Elem.pair ((A.lit 2).mul (h.nd.inc.add h.nd)) hj
  apply Elem.pair (h.nd.inc.add h.nd) hb.asEnum
  apply Elem.inr h.nd.inc
  exact Elem.ofFin i hi

theorem canSrc (he : Elem A (fun x => (D x).links) e) :
    Elem A (fun x => (D x).nodes) (fun x => (D x).plan.net.src (e x)) := by
  refine h.linkCases he (fun x l => (D x).nodes.rep ((D x).plan.net.src l)) ?_ ?_ ?_ ?_
  · intro Y B u p a hp; exact (h.pull a).gateCan hp
  · intro Y B u j a hj
    exact (h.pull a).stateCan hj (BitCan.lit B false) (fun y => Fin.last _) (h.nd.pull a)
  · intro Y B u j b a hj hb
    exact baseCan (D:=fun y => D (u y)) (h.loc a hj hb)
  · intro Y B u j b i c a hj hb hi _
    exact (h.pull a).augCan hj hb i hi

theorem canDst (he : Elem A (fun x => (D x).links) e) :
    Elem A (fun x => (D x).nodes) (fun x => (D x).plan.net.dst (e x)) := by
  refine h.linkCases he (fun x l => (D x).nodes.rep ((D x).plan.net.dst l)) ?_ ?_ ?_ ?_
  · intro Y B u p a hp; exact baseCan (D:=fun y => D (u y)) (h.atNode a hp)
  · intro Y B u j a hj
    exact (h.pull a).stateCan hj (BitCan.lit B true) (fun y => Fin.last _) (h.nd.pull a)
  · intro Y B u j b a hj hb
    exact (h.pull a).stateCan hj hb (fun _ => 0) (B.lit 0)
  · intro Y B u j b i c a hj hb hi hc
    exact (h.pull a).stateCan hj hb _ (Elem.toFin (Elem.conditional hc
      (Elem.ofFin (fun y => (i y).succ) hi.inc) (Elem.ofFin (fun y => (i y).castSucc) hi)))

end
end HardRank.Readable

#print axioms HardRank.Readable.canSrc
#print axioms HardRank.Readable.canDst
