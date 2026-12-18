import UBits

/- Polynomial bounds on any family of inputs. Indices are for proving theorems.
   A program sees only the encoded input. -/
namespace HardRank

inductive Budget where
  | var
  | con (n : Nat)
  | plus (u v : Budget)
  | times (u v : Budget)
deriving Repr

namespace Budget

def eval : Budget → Nat → Nat
  | .var, m => m
  | .con k, _ => k
  | .plus p q, m => p.eval m + q.eval m
  | .times p q, m => p.eval m * q.eval m

theorem mono (p : Budget) {x y : Nat} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p with
  | var => exact h
  | con _ => exact Nat.le_refl _
  | plus _ _ hu hv => exact Nat.add_le_add hu hv
  | times _ _ hu hv => exact Nat.mul_le_mul hu hv

def subst (q : Budget) : Budget → Budget
  | .var => q
  | .con k => .con k
  | .plus p r => .plus (subst q p) (subst q r)
  | .times p r => .times (subst q p) (subst q r)

theorem compose (p q : Budget) (x : Nat) : (subst q p).eval x = p.eval (q.eval x) := by
  induction p <;> simp_all [subst,eval]

end Budget

variable {X Y : Type}

def Small (n f : X → Nat) := ∃ p : Budget, ∀ x, f x ≤ p.eval (n x)

namespace Small

variable {n f g : X → Nat}

theorem input (n : X → Nat) : Small n n := ⟨.var,fun _ => Nat.le_refl _⟩
theorem const (n : X → Nat) (k : Nat) : Small n (fun _ => k) := ⟨.con k,fun _ => Nat.le_refl _⟩

theorem add (hf : Small n f) (hg : Small n g) : Small n (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.plus a b, fun x => Nat.add_le_add (ha x) (hb x)⟩

theorem mul (hf : Small n f) (hg : Small n g) : Small n (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.times a b, fun x => Nat.mul_le_mul (ha x) (hb x)⟩

theorem pow (hf : Small n f) (k : Nat) : Small n (fun x => (f x)^k) := by
  induction k with
  | zero => exact const n 1
  | succ k h => exact h.mul hf

theorem le (hg : Small n g) (h : ∀ x, f x ≤ g x) : Small n f := by
  obtain ⟨p,hp⟩ := hg
  exact ⟨p,fun x => Nat.le_trans (h x) (hp x)⟩

theorem lift (hf : Small n f) (u : Y → X) : Small (fun y => n (u y)) (fun y => f (u y)) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p,fun y => hp (u y)⟩

theorem trans (hf : Small n f) (hg : Small f g) : Small n g := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p.subst q,fun x => by
    rw [Budget.compose]
    exact Nat.le_trans (hq x) (q.mono (hp x))⟩

theorem cong (hf : Small n f) (e : ∀ x, f x = g x) : Small n g :=
  hf.le fun x => Nat.le_of_eq (e x).symm

theorem choose (hf : Small n f) (hg : Small n g) (c : X → Prop) [DecidablePred c] :
    Small n (fun x => if c x then f x else g x) := by
  apply (hf.add hg).le
  intro x; split <;> omega

theorem eval (n : X → Nat) (p : Budget) : Small n (fun x => p.eval (n x)) :=
  ⟨p,fun _ => Nat.le_refl _⟩

end Small

structure View (X : Type) where
  size : X → Nat
  data : X → V
  small : Small size (fun x => (data x).weight)

/-- On a promise family, one fixed program computes f with polynomial work.
    The size argument need not be accessible to the program. -/
def Can (A : View X) (f : X → V) :=
  ∃ p : Prog, (∀ x, (p.run (A.data x)).1 = f x) ∧
    Small A.size (fun x => (p.run (A.data x)).2)

def NatCan (A : View X) (f : X → Nat) := Can A (fun x => V.num (f x))

def BitCan (A : View X) (f : X → Bool) := Can A (fun x => V.bit (f x))

/-- Explicit evidence that a program viewing B can run programs designed for A. -/
structure Access (A : View X) (B : View Y) (u : Y → X) : Prop where
  size : Small B.size (fun y => A.size (u y))
  data : Can B (fun y => A.data (u y))

namespace View

def via (A : View X) (u : Y → X) : View Y :=
  ⟨fun y => A.size (u y), fun y => A.data (u y), A.small.lift u⟩

def raw (v : X → V) : View X :=
  ⟨fun x => (v x).weight, v, Small.input _⟩

def unary : View Nat :=
  ⟨id,V.num,(Small.input id).add (Small.const _ 2)⟩

theorem arg (A : View X) : Can A A.data := by
  refine ⟨.arg,fun _ => rfl,?_⟩
  exact ((Small.const _ 1).add A.small).add A.small

theorem lit (A : View X) (n : Nat) : NatCan A (fun _ => n) := by
  refine ⟨.lit n,fun _ => rfl,?_⟩
  exact ((Small.const _ 1).add A.small).add (Small.const _ (n+2))

theorem access (A : View X) (u : Y → X) : Access A (A.via u) u :=
  ⟨Small.input _, (A.via u).arg⟩

end View

namespace Can
variable {A : View X} {B : View Y} {f g : X → V} {u : Y → X}

theorem size (hf : Can A f) : Small A.size (fun x => (f x).weight) := by
  obtain ⟨p,hp,h⟩ := hf
  apply h.le
  intro x; rw [← hp]; exact Prog.output_le _ _

theorem cong (hf : Can A f) (h : ∀ x, f x = g x) : Can A g :=
  (funext h : f = g) ▸ hf

theorem pull (hf : Can A f) (a : Access A B u) : Can B (fun y => f (u y)) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := a.data
  refine ⟨.seq q p, fun y => by simp only [Prog.run, hq, hp], ?_⟩
  simp only [Prog.run, hq]
  exact (k.add (a.size.trans (h.lift u))).add (Small.const _ 1)

theorem pair (hf : Can A f) (hg : Can A g) : Can A (fun x => V.pair (f x) (g x)) := by
  have h := ((Small.const A.size 1).add hf.size).add hg.size
  obtain ⟨p,hp,pt⟩ := hf
  obtain ⟨q,hq,qt⟩ := hg
  refine ⟨.both p q,fun x => by simp only [Prog.run,hp,hq],?_⟩
  simp only [Prog.run,hp,hq,V.weight_pair]
  exact ((pt.add qt).add h).add (Small.const _ 1)

theorem primitive (hf : Can A f) (e : Prog) (h : ∀ x, (e.run (f x)).1 = g x)
    (cost : Small A.size (fun x => (e.run (f x)).2)) : Can A g := by
  obtain ⟨p,hp,ht⟩ := hf
  refine ⟨.seq p e,fun x => by simp only [Prog.run,hp,h],?_⟩
  simp only [Prog.run,hp]
  exact (ht.add cost).add (Small.const _ 1)

theorem left (hf : Can A f) : Can A (fun x => (f x).left) := by
  apply hf.primitive .first (fun _ => rfl)
  apply (((Small.const A.size 1).add hf.size).add hf.size).le
  intro x; simp only [Prog.run,Prog.emit]; cases f x <;> simp [V.left] <;> omega

theorem right (hf : Can A f) : Can A (fun x => (f x).right) := by
  apply hf.primitive .second (fun _ => rfl)
  apply (((Small.const A.size 1).add hf.size).add hf.size).le
  intro x; simp only [Prog.run,Prog.emit]; cases f x <;> simp [V.right] <;> omega

theorem tag (hf : Can A f) : NatCan A (fun x => (f x).tag) := by
  apply hf.primitive .shape (fun _ => rfl)
  apply (((Small.const A.size 1).add hf.size).add (Small.const _ 3)).le
  intro x; simp only [Prog.run,Prog.emit]; cases f x <;> simp [V.tag]

theorem value (hf : Can A f) : NatCan A (fun x => (f x).value) := by
  apply hf.primitive (.branch .shape .arg (.lit 0)) ?_ ?_
  · intro x; dsimp only; cases f x <;> rfl
  · apply ((((Small.const _ 1).add hf.size).add hf.size).mul (Small.const _ 10)).le
    intro x; simp only [Prog.run, Prog.emit]; cases f x <;> simp [V.tag] <;> omega

end Can

namespace Access
variable {Z : Type} {A : View X} {B : View Y} {C : View Z} {u : Y → X} {v : Z → Y}

theorem refl (A : View X) : Access A A id := ⟨.input _,A.arg⟩

theorem trans (a : Access A B u) (b : Access B C v) : Access A C (fun z => u (v z)) :=
  ⟨b.size.trans (a.size.lift v), a.data.pull b⟩

end Access

namespace NatCan
variable {A : View X} {B : View Y} {f g : X → Nat} {u : Y → X}

theorem size (h : NatCan A f) : Small A.size f :=
  (Can.size h).le fun _ => Nat.le_add_right _ 2

theorem pull (h : NatCan A f) (a : Access A B u) : NatCan B (fun y => f (u y)) :=
  Can.pull (f := fun x => V.num (f x)) h a

theorem cong (h : NatCan A f) (e : ∀ x, f x = g x) : NatCan A g :=
  Can.cong h fun x => congrArg V.num (e x)

theorem inc (hf : NatCan A f) : NatCan A (fun x => f x + 1) := by
  apply Can.primitive hf .inc (fun _ => rfl)
  exact ((Small.const _ 1).add (Can.size hf)).add ((Can.size hf).add (Small.const _ 1))

theorem dec (hf : NatCan A f) : NatCan A (fun x => f x - 1) := by
  apply Can.primitive hf .dec (fun _ => rfl)
  apply (((Small.const A.size 1).add (Can.size hf)).add (Can.size hf)).le
  intro x; simp [Prog.run,Prog.emit]

end NatCan
end HardRank
#print axioms HardRank.Can.pull
#print axioms HardRank.NatCan.inc
