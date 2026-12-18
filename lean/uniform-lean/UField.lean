import UTable
import UQuant
import RankEquations

/- Family-indexed scalar encodings. For a fixed finite field all functions
   of bounded arity can be implemented by finite constant tables. -/
noncomputable section
namespace HardRank

structure Numbering (K : Type) where
  card : ℕ
  ix : K ≃ Fin card

def numbering (K : Type) [Finite K] : Numbering K :=
  ⟨Nat.card K,Finite.equivFin K⟩

def Numbering.num {K : Type} (e : Numbering K) (k : K) := (e.ix k).val
def Numbering.rep {K : Type} (e : Numbering K) (k : K) := V.num (e.num k)
def Numbering.vec {K : Type} (e : Numbering K) {d : ℕ} (v : Fin d → K) :=
  V.tab (fun i => e.rep (v i))

theorem Numbering.num_inj {K : Type} (e : Numbering K) : Function.Injective e.num :=
  fun _ _ h => e.ix.injective (Fin.ext h)

theorem Numbering.vec_bound {K : Type} (e : Numbering K) {d : ℕ} (v : Fin d → K) :
    (e.vec v).weight ≤ 2+d*(1+(e.card+2)) :=
  V.tab_weight _ fun i => Nat.add_le_add_right (e.ix (v i)).isLt.le _

variable {X Y : Type} {A : View X} {B : View Y} {u : Y → X}
    {K : X → Type} {r : (x : X) → Numbering (K x)} {v w : (x : X) → K x}
    {n : X → ℕ} {t : (x : X) → Fin (n x) → K x}

def Elem (A : View X) (r : (x : X) → Numbering (K x)) (v : (x : X) → K x) :=
  NatCan A (fun x => (r x).num (v x))

def Vector (A : View X) (r : (x : X) → Numbering (K x))
    {n : X → ℕ} (v : (x : X) → Fin (n x) → K x) := Can A (fun x => (r x).vec (v x))

theorem Elem.idx (h : Elem A r v) : NatCan A (fun x => (r x).ix (v x) |>.val) := h
theorem Elem.can (h : Elem A r v) : Can A (fun x => (r x).rep (v x)) := h

theorem Elem.pull (h : Elem A r v) (a : Access A B u) :
    Elem B (fun y => r (u y)) (fun y => v (u y)) := h.idx.pull a

theorem Elem.cong (h : Elem A r v) (e : ∀ x, v x = w x) : Elem A r w :=
  h.idx.cong fun x => congrArg (r x).num (e x)

theorem Elem.eq (h : Elem A r v) (k : Elem A r w) : Test A (fun x => v x = w x) :=
  (Test.eq h.idx k.idx).cong fun x => ⟨fun e => (r x).num_inj e,fun e => congrArg (r x).num e⟩

theorem Test.iteElem {P : X → Prop} [DecidablePred P] (hp : Test A P) (h : Elem A r v)
    (k : Elem A r w) : Elem A r (fun x => if P x then v x else w x) := by
  apply NatCan.cong (hp.condNat h.idx k.idx)
  intro x; dsimp only [Numbering.num]; split <;> rfl

theorem Vector.can (h : Vector A r t) : Can A (fun x => (r x).vec (t x)) := h

theorem Vector.pull (h : Vector A r t) (a : Access A B u) :
    Vector B (fun y => r (u y)) (fun y => t (u y)) := h.can.pull a

theorem Vector.get (h : Vector A r t) (i : (x : X) → Fin (n x))
    (hi : NatCan A fun x => (i x).val) : Elem A r (fun x => t x (i x)) :=
  Can.tab_get (e:=fun x j => (r x).rep (t x j)) h.can i hi

theorem Vector.tab (hn : NatCan A n) (t : (x : X) → Fin (n x) → K x)
    (he : ∀ {Y : Type} {B : View Y} {u : Y → X} (i : (y : Y) → Fin (n (u y))),
      Access A B u → NatCan B (fun y => (i y).val) →
        Elem B (fun y => r (u y)) (fun y => t (u y) (i y))) : Vector A r t := by
  apply Can.tab hn (fun x i => (r x).rep (t x i))
  intro Y B u i a hi
  exact he i a hi

theorem Vector.eq (hn : NatCan A n) (h : Vector A r t)
    {s : (x : X) → Fin (n x) → K x} (k : Vector A r s) : Test A fun x => t x = s x := by
  apply (Test.allFin hn (fun x j => t x j = s x j) ?_).cong
  · exact fun x => ⟨fun h => funext h,fun h => congrFun h⟩
  intro Y B u i a hi
  exact ((h.pull a).get i hi).eq ((k.pull a).get i hi)

variable [∀ x, Field (K x)]

/-- Every operation must be available under every computable change of input. -/
structure FieldOps (A : View X) (r : (x : X) → Numbering (K x)) : Prop where
  size : NatCan A (fun x => (r x).card)
  zero : Elem A r (fun _ => 0)
  one : Elem A r (fun _ => 1)
  plus : ∀ {Y : Type} {B : View Y} {u : Y → X} {v w : (y : Y) → K (u y)}, Access A B u →
    Elem B (fun y => r (u y)) v → Elem B (fun y => r (u y)) w →
    Elem B (fun y => r (u y)) (fun y => v y + w y)
  times : ∀ {Y : Type} {B : View Y} {u : Y → X} {v w : (y : Y) → K (u y)}, Access A B u →
    Elem B (fun y => r (u y)) v → Elem B (fun y => r (u y)) w →
    Elem B (fun y => r (u y)) (fun y => v y * w y)
  minus : ∀ {Y : Type} {B : View Y} {u : Y → X} {v : (y : Y) → K (u y)}, Access A B u →
    Elem B (fun y => r (u y)) v → Elem B (fun y => r (u y)) (fun y => -v y)
  inverse : ∀ {Y : Type} {B : View Y} {u : Y → X} {v : (y : Y) → K (u y)}, Access A B u →
    Elem B (fun y => r (u y)) v → Elem B (fun y => r (u y)) (fun y => (v y)⁻¹)

namespace FieldOps

theorem pull (h : FieldOps A r) (a : Access A B u) : FieldOps B (fun y => r (u y)) where
  size := h.size.pull a
  zero := h.zero.pull a
  one := h.one.pull a
  plus b := h.plus (a.trans b)
  times b := h.times (a.trans b)
  minus b := h.minus (a.trans b)
  inverse b := h.inverse (a.trans b)

theorem add (h : FieldOps A r) (a : Elem A r v) (b : Elem A r w) :
    Elem A r (fun x => v x + w x) := h.plus (Access.refl A) a b

theorem mul (h : FieldOps A r) (a : Elem A r v) (b : Elem A r w) :
    Elem A r (fun x => v x * w x) := h.times (Access.refl A) a b

theorem neg (h : FieldOps A r) (a : Elem A r v) :
    Elem A r (fun x => -v x) := h.minus (Access.refl A) a

theorem inv (h : FieldOps A r) (a : Elem A r v) :
    Elem A r (fun x => (v x)⁻¹) := h.inverse (Access.refl A) a

theorem sub (h : FieldOps A r) (a : Elem A r v) (b : Elem A r w) :
    Elem A r (fun x => v x - w x) := (h.add a (h.neg b)).cong fun _ => (sub_eq_add_neg _ _).symm

end FieldOps
end HardRank
#print axioms HardRank.FieldOps.pull
#print axioms HardRank.Vector.get
