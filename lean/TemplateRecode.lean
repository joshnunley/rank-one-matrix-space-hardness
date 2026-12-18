import Templates
open Module Finset TableCode Shortening Transport AxisFit Outer
open scoped Classical
noncomputable section
namespace CrossField.Data
variable {T Q A D I J Z U : Type} [Field T] [Field Q] [Fintype U]
    [AddCommGroup A] [Module T A] [AddCommGroup D] [Module T D] {n m N : ℕ}
    {L : LocalSystem T I A J D N} {e : T ↪ Q}
    (W : Data L e Z n m) (ρ : I → Fin N → Detector T U T A)

def wires (i : I) : Row Z m N → A →ₗ[T] T
  | .inl (z,k) => (LinearMap.proj k).comp (W.u.equivFun.toLinearMap.comp (W.pull z))
  | .inr (p,t) => (LinearMap.proj t).comp (ρ i p).read

def pack (i : I) : A ↪ (Slot Z m N n → Q) := write e W.b (W.wires ρ i)

omit [Fintype U] in
theorem packed (j : J) (s : Bool) (a : A) :
    collect (W.which j s) (W.pack ρ (L.loc j s) a) = W.exportValue (L.output j s a) := by
  funext r
  rcases r with k|⟨⟨z,k⟩|p,t⟩
  · rfl
  · change e (run W.b (W.wires ρ (L.loc j s)) a (.inl (W.which j s,k)) (Fin.last n)) = _
    rw [last,wires,W.realizes]
    rfl
  rfl

def rule (i : I) : Rule Z m N n → Detector T U Q (Slot Z m N n → Q)
  | .inl g => Classical.choose (fixed_detector (T:=T) (I:=U) (small e W.b (W.wires ρ i) g))
  | .inr p => ⟨LinearMap.pi fun k => LinearMap.proj (.inr (.inr (p,k),Fin.last n)),
      fun v => (ρ i p).ask (fun k => Function.invFun e (v k))⟩

theorem wire_ok (i : I) (g : Gate n (Row Z m N)) (C : ClauseSet U) :
    (W.rule ρ i (.inl g)).eval C = test e W.b (W.wires ρ i) g :=
  Classical.choose_spec (fixed_detector (T:=T) (I:=U) (small e W.b (W.wires ρ i) g)) C

theorem packed_ok (i : I) (C : ClauseSet U) (a : A) (p : Fin N) :
    (W.rule ρ i (.inr p)).eval C (W.pack ρ i a) ↔ (ρ i p).eval C a := by
  have he (z : T) : Function.invFun e (e z) = z := Function.leftInverse_invFun e.injective z
  change ((ρ i p).ask (fun k =>
    Function.invFun e (e (run W.b (W.wires ρ i) a (.inr (p,k)) (Fin.last n))))).eval C ↔ _
  simp only [last,he]
  exact Iff.rfl

theorem gates (i : I) (C : ClauseSet U) (y : Slot Z m N n → Q) :
    (∀ g, (W.rule ρ i g).eval C y) ↔
    ∃ a, (∀ p, (ρ i p).eval C a) ∧ W.pack ρ i a = y := by
  constructor
  · intro h
    have ht : ∀ g, test e W.b (W.wires ρ i) g y := by
      intro g
      rw [← W.wire_ok ρ i g C]
      exact h (.inl g)
    obtain ⟨a,rfl⟩ := (exact_run _ _ _ _).mp ht
    exact ⟨a,fun p => (W.packed_ok ρ i C a p).mp (h (.inr p)),rfl⟩
  rintro ⟨a,ha,rfl⟩ (g|p)
  · rw [W.wire_ok]
    exact (exact_run _ _ _ _).mpr ⟨a,rfl⟩ g
  exact (W.packed_ok ρ i C a p).mpr (ha p)

variable [Fintype Q] [Fintype Z] [Fintype I] [Nonempty I] [Fintype J]
def template : Template T U Q where
  shape := W.stage
  rule p := W.rule ρ p.1 p.2

theorem common (i : I) (C : ClauseSet U) (y : Slot Z m N n → Q) :
    ((W.template ρ).stage C).checks.allowed i y ↔
    ∃ a, (∀ p, (ρ i p).eval C a) ∧ W.pack ρ i a = y := by
  rw [← W.gates ρ i C y]
  constructor
  · exact fun h p => h _ ⟨(i,p),rfl,rfl⟩
  rintro h _ ⟨⟨i,p⟩,rfl,rfl⟩
  exact h p

theorem bound (C : ClauseSet U) :
    Bounded ((W.template ρ).stage C).checks (slots (Fintype.card Z) m N n + N) := by
  intro i
  refine ⟨univ.image (fun g => (W.rule ρ i g).eval C),card_image_le.trans ?_,?_⟩
  · rw [card_univ,rule_card]
  intro f
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact ⟨(i,p),rfl,rfl⟩
  · rintro ⟨⟨i,p⟩,rfl,rfl⟩
    exact mem_image.mpr ⟨p,mem_univ _,rfl⟩

end CrossField.Data
#print axioms CrossField.Data.common
#print axioms CrossField.Data.bound
