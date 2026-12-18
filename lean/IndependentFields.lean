import RunningSums
open Module Finset TableCode Shortening Transport
open scoped Classical
noncomputable section
namespace CrossField
variable {T Q A D I J Z : Type} [Field T] [Field Q] [AddCommGroup A] [Module T A]
    [AddCommGroup D] [Module T D] {n m N : ℕ}

abbrev Row (Z : Type) (m N : ℕ) := Z × Fin m ⊕ Fin N × Fin 4
abbrev Slot (Z : Type) (m N n : ℕ) := Reg n (Row Z m N)
abbrev Rule (Z : Type) (m N n : ℕ) := Gate n (Row Z m N) ⊕ Fin N

structure Data (L : LocalSystem T I A J D N) (e : T ↪ Q) (Z : Type) (n m : ℕ) where
  b : Basis (Fin n) T A
  u : Basis (Fin m) T D
  pull : Z → A →ₗ[T] D
  which : J → Bool → Z
  realizes : ∀ j s, pull (which j s) = L.output j s
  default : Z

variable {L : LocalSystem T I A J D N} {e : T ↪ Q}
namespace Data
variable (W : Data L e Z n m)

def forms (i : I) : Row Z m N → A →ₗ[T] T
  | .inl (z,k) => (LinearMap.proj k).comp (W.u.equivFun.toLinearMap.comp (W.pull z))
  | .inr (p,t) => (LinearMap.proj t).comp (L.measure i p)

def encode (i : I) : A ↪ (Slot Z m N n → Q) := write e W.b (W.forms i)

def valid (i : I) : Rule Z m N n → (Slot Z m N n → Q) → Prop
  | .inl g => test e W.b (W.forms i) g
  | .inr p => fun y => L.relation i p
      (fun k => Function.invFun e (y (.inr (.inr (p,k),Fin.last n))))

omit [Field Q] in
theorem correct (i : I) (y : Slot Z m N n → Q) :
    (∀ g, W.valid i g y) ↔ ∃ a, L.checks.allowed i a ∧ W.encode i a = y := by
  have he (a : T) : Function.invFun e (e a) = a := Function.leftInverse_invFun e.injective a
  have hr (a : A) (p : Fin N) :
      W.valid i (.inr p) (W.encode i a) ↔ L.relation i p (L.measure i p a) := by
    change L.relation i p (fun k =>
      Function.invFun e (e (run W.b (W.forms i) a (.inr (p,k)) (Fin.last n)))) ↔ _
    simp only [last,he]
    exact Iff.rfl
  rw [show (∀ g, W.valid i g y) ↔ (∀ g, test e W.b (W.forms i) g y) ∧
      ∀ p, W.valid i (.inr p) y from
        ⟨fun h => ⟨fun g => h (.inl g),fun p => h (.inr p)⟩,
          fun h g => by cases g with
            | inl g => exact h.1 g
            | inr p => exact h.2 p⟩,exact_run]
  constructor
  · rintro ⟨⟨a,rfl⟩,h⟩
    exact ⟨a,(L.passing _ _).mpr ((L.valid_iff _ _).mpr fun p => (hr a p).mp (h p)),rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨⟨a,rfl⟩,fun p => (hr a p).mpr ((L.valid_iff _ _).mp ((L.passing _ _).mp ha) p)⟩

def collect (z : Z) : (Slot Z m N n → Q) →ₗ[Q] (Slot Z m N n → Q) :=
  LinearMap.pi fun r => match r with
  | .inr (.inl (_,k),_) => LinearMap.proj (.inr (.inl (z,k),Fin.last n))
  | _ => 0

def exportValue : D ↪ (Slot Z m N n → Q) where
  toFun a r := match r with
    | .inr (.inl (_,k),_) => e (W.u.equivFun a k)
    | _ => 0
  inj' := by
    intro a b h
    apply W.u.equivFun.injective
    exact funext fun k => e.injective (congrFun h (.inr (.inl (W.default,k),0)))

theorem collected (j : J) (s : Bool) (a : A) :
    collect (W.which j s) (W.encode (L.loc j s) a) = W.exportValue (L.output j s a) := by
  funext r
  rcases r with k|⟨⟨z,k⟩|p,t⟩
  · rfl
  · change e (run W.b (W.forms (L.loc j s)) a (.inl (W.which j s,k)) (Fin.last n)) = _
    rw [last,forms,W.realizes]
    rfl
  rfl

def program : Program Q (Slot Z m N n → Q) (Tag Q) I J (I × Rule Z m N n) where
  loc := L.loc
  output j s := collect (W.which j s)
  atNode p := p.1
  test p := W.valid p.1 p.2
  small := by
    rintro ⟨i,g|p⟩
    · exact small _ _ _ _
    exact ⟨LinearMap.pi fun k => LinearMap.proj (.inr (.inr (p,k),Fin.last n)),
      fun v => L.relation i p (fun k => Function.invFun e (v k)),rfl⟩

def transfer : AtSite L.checks W.program.system where
  input := W.encode
  output := W.exportValue
  left := rfl
  right := rfl
  allowed := by
    intro i y
    rw [← W.correct]
    constructor
    · exact fun h p => h _ ⟨(i,p),rfl,rfl⟩
    rintro h _ ⟨⟨i,p⟩,rfl,rfl⟩
    exact h p
  lhs j a _ := W.collected j false a
  rhs j a _ := W.collected j true a

end Data
end CrossField
#print axioms CrossField.Data.transfer
