import DyadicBasis
namespace Outer.Circuit

/- A sequential description of an AND-inverter graph. A reference
to a source or a previously produced gate can be used any number
of times. Inversion on edges, constants and fanout are free. -/
inductive Edge (I : Type) where
  | const (v : Bool)
  | src (i : I) (phase : Bool)

variable {I J : Type} {g : ℕ}

def Edge.value (x : I → Bool) : Edge I → Bool
  | .const b => b
  | .src i p => if x i then p else !p

def Edge.sign (p : Bool) : Edge I → Edge I
  | .const b => .const (if b then p else !p)
  | .src i b => .src i (if b then p else !p)

theorem Edge.signed (p : Bool) (x : I → Bool) (e : Edge I) :
    value x (e.sign p) = if value x e then p else !p := by
  cases e with
  | const _ => rfl
  | src i b => cases hx : x i <;> cases b <;> cases p <;> simp [value,sign,hx]

def Edge.plug (f : I → Edge J) : Edge I → Edge J
  | .const b => .const b
  | .src i p => (f i).sign p

theorem Edge.substitute (f : I → Edge J) (x : J → Bool) (e : Edge I) :
    value x (e.plug f) = value (fun i => value x (f i)) e := by
  cases e with
  | const => rfl
  | src i p => exact signed p x (f i)

def Edge.weaken : Edge I → Edge (Option I)
  | .const b => .const b
  | .src i p => .src (some i) p

def Edge.under (f : I → Edge J) : Option I → Edge (Option J)
  | none => .src none true
  | some i => (f i).weaken

def extend (x : I → Bool) (b : Bool) : Option I → Bool
  | none => b
  | some i => x i

theorem extension (f : I → Edge J) (x : J → Bool) (b : Bool) :
    (fun i => Edge.value (extend x b) (Edge.under f i)) =
      extend (fun i => Edge.value x (f i)) b := by
  funext i
  cases i with
  | none => cases b <;> rfl
  | some i =>
    change Edge.value (extend x b) (f i).weaken = Edge.value x (f i)
    cases f i <;> rfl

inductive Graph : Type → ℕ → Type 1
  | out {I : Type} (e : Edge I) : Graph I 0
  | gate {I : Type} {g : ℕ} (u v : Edge I) (rest : Graph (Option I) g) : Graph I (g+1)

def Graph.run {I : Type} {g : ℕ} : Graph I g → (I → Bool) → Bool
  | .out e, x => e.value x
  | .gate u v r, x => r.run (extend x (u.value x && v.value x))

def Graph.plug {I J : Type} {g : ℕ} : Graph I g → (I → Edge J) → Graph J g
  | .out e, f => .out (e.plug f)
  | .gate u v r, f => .gate (u.plug f) (v.plug f) (r.plug (Edge.under f))

theorem Graph.rewire (c : Graph I g) (f : I → Edge J) (x : J → Bool) :
    (c.plug f).run x = c.run (fun i => (f i).value x) := by
  induction c generalizing J with
  | out e => exact Edge.substitute f x e
  | gate u v c ih =>
    rw [plug,run,run,ih,extension,Edge.substitute,Edge.substitute]

def edge {s : ℕ} : Penalty.Wire s → Edge (Penalty.Bit s)
  | .const b => .const b
  | .input i p => .src i p

theorem edge_eq {s : ℕ} (x : Penalty.Bit s → Bool) (w : Penalty.Wire s) :
    Edge.value x (edge w) = Penalty.Wire.read x w := by
  cases w <;> rfl

end Outer.Circuit
#print axioms Outer.Circuit.Graph.rewire
#print axioms Outer.Circuit.edge_eq
