import UParity
import UDistance
noncomputable section
namespace HardRank.Fibers
open TableCode Matrix
open scoped Classical

variable {X : Type} {A : View X} {I V J : X → Type}
    {C : (x : X) → Checks (I x) (V x) (J x) (V x)}
    {i : (x : X) → Numbering (I x)} {l : (x : X) → Numbering (V x)}
    {j : (x : X) → Numbering (J x)}

def loc {I V J : Type} (C : Checks I V J V) (b : Bool) (e : J) :=
  if b then C.right e else C.left e
def act {I V J : Type} (C : Checks I V J V) (b : Bool) (e : J) :=
  if b then C.rhs e else C.lhs e

/-- Only required at the final width, where it is cheap to list every
    label. The numbering of entries is independent of the test algorithm. -/
structure Effective (A : View X) (C : (x : X) → Checks (I x) (V x) (J x) (V x))
    (i : (x : X) → Numbering (I x)) (l : (x : X) → Numbering (V x))
    (j : (x : X) → Numbering (J x)) : Prop where
  ni : NatCan A fun x => (i x).card
  nl : NatCan A fun x => (l x).card
  nj : NatCan A fun x => (j x).card
  site : ∀ {Y : Type} {B : View Y} {u : Y → X} {e : (y : Y) → J (u y)}
    (b : Bool), Access A B u → Elem B (fun y => j (u y)) e →
    Elem B (fun y => i (u y)) (fun y => loc (C (u y)) b (e y))
  output : ∀ {Y : Type} {B : View Y} {u : Y → X} {e : (y : Y) → J (u y)}
    {v : (y : Y) → V (u y)} (b : Bool), Access A B u → Elem B (fun y => j (u y)) e →
    Elem B (fun y => l (u y)) v →
    Elem B (fun y => l (u y)) (fun y => act (C (u y)) b (e y) (v y))
  allowed : ∀ {Y : Type} {B : View Y} {u : Y → X} {k : (y : Y) → I (u y)}
    {v : (y : Y) → V (u y)}, Access A B u → Elem B (fun y => i (u y)) k →
    Elem B (fun y => l (u y)) v → Test B (fun y => (C (u y)).allowed (k y) (v y))

variable (F : Type) [Field F] [Finite F]

theorem Effective.array (h : Effective A C i l j) :
    Mat A (fun _ => numbering F) (fun x => Fibers.array F (C x) (i x) (l x) (j x)) := by
  have hn := h.ni.mul h.nl
  apply Mat.tab (hn.add (h.nj.mul h.nl)) hn
  intro Y B u z k a hz hk
  let x (y : Y) := (cols (i (u y)) (l (u y))).ix.symm (k y)
  have hx : Elem B (fun y => (i (u y)).prod (l (u y))) x :=
    Elem.unindex (fun y => (i (u y)).prod (l (u y))) k hk
  let read (y : Y) (t : Fin ((i (u y)).card * (l (u y)).card) ⊕
      Fin ((j (u y)).card * (l (u y)).card)) :=
    entry F (C (u y))
      ((Equiv.sumCongr ((i (u y)).prod (l (u y))).ix ((j (u y)).prod (l (u y))).ix).symm t)
      (x y)
  apply Elem.sumCases (hn.pull a) z hz read
  · intro Z D v p g hp
    have r := a.trans g
    have ht := Elem.unindex (fun t => (i (u (v t))).prod (l (u (v t)))) p hp
    obtain ⟨ha,hb⟩ := Elem.unpair (h.nl.pull r) ht
    exact ((ht.eq (hx.pull g)).and (h.allowed r ha hb).not).iteElem
      (Elem.const D (numbering F) 1) (Elem.const D (numbering F) 0)
  intro Z D v p g hp
  have r := a.trans g
  have ht := Elem.unindex (fun t => (j (u (v t))).prod (l (u (v t)))) p hp
  obtain ⟨he,hb⟩ := Elem.unpair (h.nl.pull r) ht
  obtain ⟨ha,hv⟩ := Elem.unpair (h.nl.pull r) (hx.pull g)
  let w (t : Z) := ((j (u (v t))).prod (l (u (v t)))).ix.symm (p t)
  have hpick (b : Bool) : Elem D (fun _ => numbering F) (fun t =>
      pick F (loc (C (u (v t))) b (w t).1) (act (C (u (v t))) b (w t).1)
        (w t).2 (x (v t))) :=
    (((h.site b r he).eq ha).and ((h.output b r he hv).eq hb)).iteElem
      (Elem.const D (numbering F) 1) (Elem.const D (numbering F) 0)
  exact (FieldOps.fixed D (numbering F)).sub (hpick false) (hpick true)

theorem Effective.checks (h : Effective A C i l j) {t : X → ℕ} (ht : NatCan A t)
    (htp : ∀ x, 0 < t x) (hnp : ∀ x, 1 < (cols (i x) (l x)).card) :
    ∃ H : X → CheckInput F, Can A (fun x => (H x).data) ∧
      ∀ x, H x = CheckInput.mk _ _ _ (Fibers.array F (C x) (i x) (l x) (j x)) (hnp x) (htp x) := by
  have hn := h.ni.mul h.nl
  refine ⟨fun x => CheckInput.mk _ _ _ (Fibers.array F (C x) (i x) (l x) (j x)) (hnp x) (htp x),
    Can.pair (Can.pair hn (Can.pair (hn.add (h.nj.mul h.nl)) ht))
    (h.array F).can,fun _ => rfl⟩

end HardRank.Fibers
#print axioms HardRank.Fibers.Effective.checks
