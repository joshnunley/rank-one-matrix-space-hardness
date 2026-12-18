import UCheckTable

/- Stages may have very large label alphabets. A Deck carries explicit
   orders for indices, linear coordinates for labels, and actual small tests.
   Only its last stage ever requires enumerating labels. -/
noncomputable section
namespace HardRank
open Shortening Module

structure Deck (K : Type) [Field K] where
  S : Stage K
  sites : Numbering S.I
  edges : Numbering S.J
  gates : Numbering S.P
  d : ℕ
  coord : S.V ≃ₗ[K] (Fin d → K)
  tag : S.P → S.V →ₗ[K] Tag K
  guard : S.P → Tag K → Prop
  exactTest : ∀ p, S.code.test p = fun v => guard p (tag p v)

namespace Deck
variable {K : Type} [Field K] (D : Deck K)
def labels (r : Numbering K) := (r.powers D.d).via D.coord.toEquiv

theorem width : D.d = D.S.width := by
  have h := D.coord.finrank_eq
  rw [finrank_pi,Fintype.card_fin] at h
  exact h.symm

theorem counts : D.sites.card + D.edges.card + D.gates.card = D.S.count := by
  rw [D.sites.card_eq,D.edges.card_eq,D.gates.card_eq]; rfl

theorem site_count : D.sites.card = D.S.tables := D.sites.card_eq

theorem total (r : Numbering K) :
    (D.sites.prod (D.labels r)).card = Outer.Parameters.Entries D.S :=
  (D.sites.prod (D.labels r)).card_eq

theorem allowed (i : D.S.I) (v : D.S.V) : D.S.checks.allowed i v ↔
    ∀ p, D.S.code.atNode p = i → D.guard p (D.tag p v) := by
  constructor
  · intro h p hp
    exact h _ ⟨p,hp,D.exactTest p⟩
  rintro h _ ⟨p,hp,rfl⟩
  rw [D.exactTest]
  exact h p hp

end Deck

variable {X Y : Type} {A : View X} {B : View Y} {u : Y → X}
    {K : X → Type} [∀ x, Field (K x)] {r : (x : X) → Numbering (K x)}
    {D : (x : X) → Deck (K x)}

def Label (A : View X) (r : (x : X) → Numbering (K x)) (D : (x : X) → Deck (K x))
    (v : (x : X) → (D x).S.V) := Vector A r (fun x => (D x).coord (v x))

/-- Access to a compressed system. In particular, the test algorithm sees
    only the four tag coordinates. -/
structure Readable (A : View X) (r : (x : X) → Numbering (K x)) (D : (x : X) → Deck (K x)) :
    Prop where
  ni : NatCan A fun x => (D x).sites.card
  nj : NatCan A fun x => (D x).edges.card
  np : NatCan A fun x => (D x).gates.card
  nd : NatCan A fun x => (D x).d
  loc : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (D (u y)).S.J} {b : Y → Bool},
    Access A B u → Elem B (fun y => (D (u y)).edges) j → BitCan B b →
    Elem B (fun y => (D (u y)).sites) (fun y => (D (u y)).S.code.loc (j y) (b y))
  output : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (D (u y)).S.J} {b : Y → Bool}
    {v : (y : Y) → (D (u y)).S.V},
    Access A B u → Elem B (fun y => (D (u y)).edges) j → BitCan B b →
    Label B (fun y => r (u y)) (fun y => D (u y)) v →
    Label B (fun y => r (u y)) (fun y => D (u y))
      (fun y => (D (u y)).S.code.output (j y) (b y) (v y))
  atNode : ∀ {Y : Type} {B : View Y} {u : Y → X} {p : (y : Y) → (D (u y)).S.P},
    Access A B u → Elem B (fun y => (D (u y)).gates) p →
    Elem B (fun y => (D (u y)).sites) (fun y => (D (u y)).S.code.atNode (p y))
  tag : ∀ {Y : Type} {B : View Y} {u : Y → X} {p : (y : Y) → (D (u y)).S.P}
    {v : (y : Y) → (D (u y)).S.V},
    Access A B u → Elem B (fun y => (D (u y)).gates) p →
    Label B (fun y => r (u y)) (fun y => D (u y)) v →
    Vector B (fun y => r (u y)) (fun y => (D (u y)).tag (p y) (v y))
  guard : ∀ {Y : Type} {B : View Y} {u : Y → X} {p : (y : Y) → (D (u y)).S.P}
    {z : (y : Y) → Tag (K (u y))},
    Access A B u → Elem B (fun y => (D (u y)).gates) p →
    Vector B (fun y => r (u y)) z →
    Test B (fun y => (D (u y)).guard (p y) (z y))

theorem Readable.pull (h : Readable A r D) (a : Access A B u) :
    Readable B (fun y => r (u y)) (fun y => D (u y)) where
  ni := h.ni.pull a
  nj := h.nj.pull a
  np := h.np.pull a
  nd := h.nd.pull a
  loc b := h.loc (a.trans b)
  output b := h.output (a.trans b)
  atNode b := h.atNode (a.trans b)
  tag b := h.tag (a.trans b)
  guard b := h.guard (a.trans b)

theorem label_iff (hr : NatCan A fun x => (r x).card) (hd : NatCan A fun x => (D x).d)
    (hb : Small A.size (fun x => (r x).card ^ (D x).d))
    {v : (x : X) → (D x).S.V} :
    Elem A (fun x => (D x).labels (r x)) v ↔ Label A r D v := by
  change Elem A (fun x => (r x).powers (D x).d) (fun x => (D x).coord (v x)) ↔ _
  exact ⟨fun h => Elem.asVector hr hd hb h,fun h => Vector.asElem hr hd hb h⟩

theorem Readable.final (h : Readable A r D) (hr : NatCan A fun x => (r x).card)
    (hb : Small A.size (fun x => (r x).card ^ (D x).d)) :
    Fibers.Effective A (fun x => (D x).S.checks) (fun x => (D x).sites)
      (fun x => (D x).labels (r x)) (fun x => (D x).edges) where
  ni := h.ni
  nj := h.nj
  nl := hr.powOfBound h.nd hb
  site := by
    intro Y B u j b a hj
    have t := h.loc a hj (BitCan.lit B b)
    cases b <;> exact t
  output := by
    intro Y B u j v b a hj hv
    have g := label_iff (D:=fun y => D (u y)) (r:=fun y => r (u y))
      (v:=v) (hr.pull a) (h.nd.pull a) (a.size.trans (hb.lift u))
    have ht := h.output a hj (BitCan.lit B b) (g.mp hv)
    apply (label_iff (D:=fun y => D (u y)) (r:=fun y => r (u y))
      (hr.pull a) (h.nd.pull a) (a.size.trans (hb.lift u))).mpr
    cases b <;> exact ht
  allowed := by
    intro Y B u i v a hi hv
    have he := (label_iff (D:=fun y => D (u y)) (r:=fun y => r (u y))
      (v:=v) (hr.pull a) (h.nd.pull a) (a.size.trans (hb.lift u))).mp hv
    apply (Test.forallEnum (r:=fun y => (D (u y)).gates) (h.np.pull a)
      (fun y p => (D (u y)).S.code.atNode p = i y →
        (D (u y)).guard p ((D (u y)).tag p (v y))) ?_).cong
    · intro y; exact ((D (u y)).allowed _ _).symm
    intro Z C w p b hp
    have hh : Label C (fun z => r (u (w z))) (fun z => D (u (w z))) (fun z => v (w z)) :=
      Vector.pull he b
    have hc := a.trans b
    have ht := h.guard hc hp (h.tag hc hp hh)
    exact ((((h.atNode hc hp).eq (hi.pull b)).not).or ht).cong fun _ => imp_iff_not_or.symm

end HardRank
#print axioms HardRank.Readable.final
