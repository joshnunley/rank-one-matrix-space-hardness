import UStore

noncomputable section
namespace HardRank
open Shortening
open scoped Classical
variable {X : Type} {A : View X} {K : X → Type} [∀ x, Field (K x)]
    {r : (x : X) → Numbering (K x)} {D : (x : X) → Deck (K x)}

theorem Readable.store (h : Readable A r D) (k : FieldOps A r) :
    Can A (fun x => (D x).store (r x)) := by
  apply Can.pair (Can.pair (Can.pair h.ni h.nj) (Can.pair h.np h.nd))
  apply Can.pair
  · apply Can.listing (i:=fun x => (D x).edges) h.nj
    intro Y B u j a hj
    apply Can.listing (i:=fun _ => Numbering.bool) (B.lit 2)
    intro Z C v b g hb
    have hg := a.trans g
    apply Can.pair (h.loc hg (hj.pull g) hb.asBit).can
    apply (k.pull hg).coeff (h.nd.pull hg) (h.nd.pull hg)
      (e:=fun z => (D (u (v z))).coord) (f:=fun z => (D (u (v z))).coord)
      (L:=fun z => (D (u (v z))).S.code.output (j (v z)) (b z))
    intro T W t w c hw
    exact h.output (hg.trans c) (hj.pull (g.trans c)) (hb.asBit.pull c) (v:=w) hw
  · apply Can.listing (i:=fun x => (D x).gates) h.np
    intro Y B u p a hp
    apply Can.pair (h.atNode a hp).can
    apply Can.pair
    · apply (k.pull a).coeff (h.nd.pull a) (B.lit 4)
        (e:=fun y => (D (u y)).coord) (f:=fun y => LinearEquiv.refl (K (u y)) _)
        (L:=fun y => (D (u y)).tag (p y))
      intro Z C v w b hw
      exact h.tag (a.trans b) (hp.pull b) (v:=w) hw
    · apply Can.listing (i:=fun y => (r (u y)).powers 4) ((k.size.pull a).pow 4)
      intro Z C v w b hw
      have hk := k.size.pull (a.trans b)
      have hz := Elem.asVector (r:=fun z => r (u (v z))) hk (C.lit 4) (hk.pow 4).size hw
      exact (h.guard (a.trans b) (hp.pull b) hz).decide

theorem loadDeck (k : FieldOps A r) (s : Can A (fun x => (D x).store (r x))) :
    Readable A r D := by
  have hi : NatCan A (fun x => (D x).sites.card) := s.left.left.left
  have hj : NatCan A (fun x => (D x).edges.card) := s.left.left.right
  have hp : NatCan A (fun x => (D x).gates.card) := s.left.right.left
  have hd : NatCan A (fun x => (D x).d) := s.left.right.right
  have edge : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (D (u y)).S.J}
      {b : Y → Bool}, Access A B u → Elem B (fun y => (D (u y)).edges) j → BitCan B b →
      Can B (fun y => (D (u y)).edgeData (r (u y)) (j y) (b y)) := by
    intro Y B u j b a hj hb
    have h := Can.fetch (f:=fun y z => Numbering.bool.listing ((D (u y)).edgeData (r (u y)) z))
      (s.right.left.pull a) hj
    exact Can.fetch (f:=fun y => (D (u y)).edgeData (r (u y)) (j y)) h hb.asEnum
  have gate : ∀ {Y : Type} {B : View Y} {u : Y → X} {p : (y : Y) → (D (u y)).S.P},
      Access A B u → Elem B (fun y => (D (u y)).gates) p →
      Can B (fun y => (D (u y)).gateData (r (u y)) (p y)) := by
    intro Y B u p a hp
    exact Can.fetch (f:=fun y => (D (u y)).gateData (r (u y))) (s.right.right.pull a) hp
  refine ⟨hi,hj,hp,hd,?_,?_,?_,?_,?_⟩
  · intro Y B u j b a hj hb
    exact (edge a hj hb).left
  · intro Y B u j b v a hj hb hv
    exact (k.pull a).applyCoeff (hd.pull a) (hd.pull a)
      (e:=fun y => (D (u y)).coord) (f:=fun y => (D (u y)).coord)
      (L:=fun y => (D (u y)).S.code.output (j y) (b y)) (v:=v) (edge a hj hb).right hv
  · intro Y B u p a hp
    exact (gate a hp).left
  · intro Y B u p v a hp hv
    exact (k.pull a).applyCoeff (hd.pull a) (B.lit 4)
      (e:=fun y => (D (u y)).coord) (f:=fun y => LinearEquiv.refl (K (u y)) _)
      (L:=fun y => (D (u y)).tag (p y)) (v:=v) (gate a hp).right.left hv
  · intro Y B u p z a hp hz
    have hk := k.size.pull a
    have he := Vector.asElem (r:=fun y => r (u y)) hk (B.lit 4) (hk.pow 4).size hz
    exact Test.of_decide (Can.fetch (f:=fun y w => V.bit (decide ((D (u y)).guard (p y) w)))
      (gate a hp).right.right he)

end HardRank
#print axioms HardRank.Readable.store
#print axioms HardRank.loadDeck
