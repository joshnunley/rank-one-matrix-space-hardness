import UCases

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

theorem nodeCount : NatCan A (fun x => (D x).nodes.card) :=
  (h.ni.add h.np).add (h.nj.mul ((A.lit 2).mul (h.nd.inc.add h.nd)))

theorem linkCount : NatCan A (fun x => (D x).links.card) :=
  (h.np.add h.nj).add (h.nj.mul ((A.lit 2).mul ((A.lit 1).add (h.nd.mul (A.lit 2)))))

theorem nodeCases (hn : Elem A (fun x => (D x).nodes) n)
    (f : (x : X) → (D x).Nodes → V)
    (base : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : (y : Y) → (D (u y)).S.I},
      Access A B u → Elem B (fun y => (D (u y)).sites) i →
      Can B (fun y => f (u y) (Plan.base (i y))))
    (gate : ∀ {Y : Type} {B : View Y} {u : Y → X} {p : (y : Y) → (D (u y)).S.P},
      Access A B u → Elem B (fun y => (D (u y)).gates) p →
      Can B (fun y => f (u y) (Plan.gate (p y))))
    (state : ∀ {Y : Type} {B : View Y} {u : Y → X} (j : (y : Y) → (D (u y)).S.J)
      (b : Y → Bool) (i : (y : Y) → Fin ((D (u y)).d+1)),
      Access A B u → Can B (fun y => f (u y) (Plan.state (j y) (b y) (i y))))
    (aug : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (D (u y)).S.J}
      {b : Y → Bool} {i : (y : Y) → Fin (D (u y)).d},
      Access A B u → Elem B (fun y => (D (u y)).edges) j → BitCan B b →
      NatCan B (fun y => (i y).val) → Can B (fun y => f (u y) (Plan.aug (j y) (b y) (i y)))) :
    Can A (fun x => f x (n x)) := by
  unfold Deck.nodes at hn
  refine Can.sumCases (h.ni.add h.np) hn f ?_ ?_
  · intro Y B u w a hw
    exact Can.sumCases (h.ni.pull a) hw (fun y z => f (u y) (.inl z))
      (fun g e => base (a.trans g) e) (fun g e => gate (a.trans g) e)
  intro Y B u w a hw
  have hs := (h.nd.inc.add h.nd).pull a
  obtain ⟨hj,hc⟩ := Elem.unpair ((B.lit 2).mul hs) hw
  obtain ⟨hb,hi⟩ := Elem.unpair hs hc
  refine Can.sumCases (h.nd.inc.pull a) hi
    (fun y z => f (u y) (.inr ((w y).1,(w y).2.1,z))) ?_ ?_
  · intro Z C v i g _
    exact state (fun z => (w (v z)).1) (fun z => (w (v z)).2.1) i (a.trans g)
  · intro Z C v i g h'
    exact aug (i:=i) (a.trans g) (hj.pull g) (hb.asBit.pull g) h'.toFin

theorem linkCases (he : Elem A (fun x => (D x).links) e)
    (f : (x : X) → (D x).Links → V)
    (gate : ∀ {Y : Type} {B : View Y} {u : Y → X} {p : (y : Y) → (D (u y)).S.P},
      Access A B u → Elem B (fun y => (D (u y)).gates) p →
      Can B (fun y => f (u y) (.inl (.inl (p y)))))
    (edge : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (D (u y)).S.J},
      Access A B u → Elem B (fun y => (D (u y)).edges) j →
      Can B (fun y => f (u y) (.inl (.inr (j y)))))
    (first : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (D (u y)).S.J}
      {b : Y → Bool},
      Access A B u → Elem B (fun y => (D (u y)).edges) j → BitCan B b →
      Can B (fun y => f (u y) (.inr (j y,b y,none))))
    (step : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (D (u y)).S.J}
      {b : Y → Bool} {i : (y : Y) → Fin (D (u y)).d} {c : Y → Bool},
      Access A B u → Elem B (fun y => (D (u y)).edges) j → BitCan B b →
      NatCan B (fun y => (i y).val) → BitCan B c →
      Can B (fun y => f (u y) (.inr (j y,b y,some (i y,c y))))) :
    Can A (fun x => f x (e x)) := by
  unfold Deck.links at he
  refine Can.sumCases (h.np.add h.nj) he f ?_ ?_
  · intro Y B u w a hw
    exact Can.sumCases (h.np.pull a) hw (fun y z => f (u y) (.inl z))
      (fun g e => gate (a.trans g) e) (fun g e => edge (a.trans g) e)
  intro Y B u w a hw
  have hs := (B.lit 1).add ((h.nd.pull a).mul (B.lit 2))
  obtain ⟨hj,hc⟩ := Elem.unpair ((B.lit 2).mul hs) hw
  obtain ⟨hb,hi⟩ := Elem.unpair hs hc
  refine Can.optCases hi (fun y z => f (u y) (.inr ((w y).1,(w y).2.1,z)))
    (first a hj hb.asBit) ?_
  intro Z C v ic g h'
  obtain ⟨ht,hd⟩ := Elem.unpair (C.lit 2) h'
  exact step (i:=fun z => (ic z).1) (a.trans g) (hj.pull g) (hb.asBit.pull g) ht.toFin hd.asBit

end
end HardRank.Readable

#print axioms HardRank.Readable.linkCases
