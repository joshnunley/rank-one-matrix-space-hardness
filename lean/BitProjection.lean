import DirectBasis
open Polynomial Finset Module DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Penalty
variable {E F : Type} [Field E] [Field F] {n m r : ℕ}

open AxisFit Routing
variable {s w : ℕ}

abbrev Bit (s : ℕ) := Fin s × Fin s × Fin s × Bool × Bool × Bool
def formula (X : Bit s → Bool) : ClauseSet (Fin s) :=
  fun i j k a b c => X (i,j,k,a,b,c) = true

/-- Projections include constants, copies and complements. -/
inductive Wire (s : ℕ) where
  | const (v : Bool)
  | input (i : Bit s) (v : Bool)

def Wire.read (X : Bit s → Bool) : Wire s → Bool
  | .const v => v
  | .input i v => if X i then v else !v

def connect : Routing.Flag (Fin s) → (Bool → Bool) → Wire s
  | .always, f => .const (f true)
  | .read i j k a b c b', f =>
    if f false = f true then .const (f true) else .input (i,j,k,a,b,c) (f b')

theorem wiring (X : Bit s → Bool) (g : Routing.Flag (Fin s)) (f : Bool → Bool) :
    Wire.read X (connect g f) = f (decide (Flag.live (formula X) g)) := by
  cases g with
  | always => exact congrArg f (decide_eq_true (show Flag.live (formula X) .always from trivial)).symm
  | read i j k a b c t =>
    cases t <;> cases hx : X (i,j,k,a,b,c) <;> cases h0 : f false <;> cases h1 : f true <;>
      simp [connect,Wire.read,Flag.live,formula,hx,h0,h1]

abbrev Index (m w : ℕ) := (Fin m × Fin m) × Fin (3*m) × Fin (3*m) × Fin w

def signal (enc : F → Fin w → Bool) (B : Fin m × Fin m → Square F (3*m))
    (k : Index m w) : Bool := enc (B k.1 k.2.1 k.2.2.1) k.2.2.2

def project (D : Fin m → Routing.Flag (Fin s)) (U : Options F m)
    (enc : F → Fin w → Bool) (k : Index m w) : Wire s :=
  connect (D k.1.2) (fun b => enc (U k.1 b k.2.1 k.2.2.1) k.2.2.2)

omit [Field F] in
theorem bits (D : Fin m → Routing.Flag (Fin s)) (U : Options F m)
    (enc : F → Fin w → Bool) (X : Bit s → Bool) (k : Index m w) :
    Wire.read X (project D U enc k) = signal enc (chooseBasis D U (formula X)) k :=
  wiring _ _ _

theorem counts {K d : ℕ} (hm : 3*m ≤ (K+s)^d) :
    Fintype.card (Bit s) = 8*s^3 ∧
    Fintype.card (Index m w) ≤ w*(K+s)^(4*d) := by
  constructor
  · simp only [Bit,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  simp only [Index,Fintype.card_prod,Fintype.card_fin]
  calc
    _ = w*m^2*(3*m)^2 := by ring
    _ ≤ w*((K+s)^d)^2*((K+s)^d)^2 := by
      have h : m ≤ (K+s)^d := by omega
      gcongr
    _ = _ := by rw [Nat.mul_comm 4 d,pow_mul]; ring

/-- Boolean output for any fixed-width representation of field
elements. Every output wire is independent of the formula. -/
theorem boolean_projection {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ m : ℕ, s ≤ m ∧ 3*m ≤ (K+s)^d ∧
    ∀ (F : Type) [Field F] [Finite F] (w : ℕ) (enc : F ↪ (Fin w → Bool)),
      Fintype.card (Index m w) ≤ w*(K+s)^(4*d) ∧
      ∃ output : Index m w → Wire s, ∀ X : Bit s → Bool,
        ∃ B : Fin m × Fin m → Square F (3*m),
          (∀ k, Wire.read X (output k) = signal enc B k) ∧ LinearIndependent F B ∧
          Separates (Submodule.span F (Set.range B)) ε (∃ x, Satisfies (formula X) x) := by
  obtain ⟨K,d,h⟩ := direct_basis he hu
  refine ⟨K,d,?_⟩
  intro s
  obtain ⟨m,hs,hm,D,hD⟩ := h s
  refine ⟨m,hs,hm,?_⟩
  intro F f hf w enc
  obtain ⟨U,_,hU⟩ := hD F
  exact ⟨(counts hm).2,project D U enc,fun X =>
    ⟨chooseBasis D U (formula X),bits D U enc X,hU (formula X)⟩⟩

end Outer.Penalty
#print axioms Outer.Penalty.wiring
#print axioms Outer.Penalty.counts
#print axioms Outer.Penalty.boolean_projection
