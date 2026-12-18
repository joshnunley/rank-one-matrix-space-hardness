import Schedule
open Module TableCode Shortening Finset
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T Q I A J D ι : Type} [Field T] [Field Q] [AddCommGroup A] [Module T A]
  [AddCommGroup D] [Module T D] [Fintype ι] {N : ℕ}

def SmallTest (T : Type) [Field T] {A : Type} [AddCommGroup A] [Module T A] (f : A → Prop) :=
  ∃ (u : A →ₗ[T] Tag T) (P : Tag T → Prop), f = fun x => P (u x)

def LocalTests (T : Type) [Field T] {A : Type} [AddCommGroup A] [Module T A]
    (N : ℕ) (f : A → Prop) :=
  ∃ test : Fin N → A → Prop, (∀ p, SmallTest T (test p)) ∧ ∀ a, f a ↔ ∀ p, test p a

/-- A linear projection system with bounded local tests over the base field. -/
structure LocalSystem (T I A J D : Type) [Field T] [AddCommGroup A] [Module T A]
    [AddCommGroup D] [Module T D] (N : ℕ) where
  loc : J → Bool → I
  output : J → Bool → A →ₗ[T] D
  valid : I → A → Prop
  tests : ∀ i, LocalTests T N (valid i)

namespace LocalSystem
variable (L : LocalSystem T I A J D N)

def checks : Checks I A J D where
  left j := L.loc j false
  right j := L.loc j true
  lhs j := L.output j false
  rhs j := L.output j true
  predicates i := {L.valid i}

theorem passing (i : I) (a : A) : L.checks.allowed i a ↔ L.valid i a :=
  ⟨fun h => h _ rfl,fun h _ he => (show _ = L.valid i from he).symm ▸ h⟩

def measure (i : I) (p : Fin N) :=
  Classical.choose ((Classical.choose_spec (L.tests i)).1 p)
def relation (i : I) (p : Fin N) :=
  Classical.choose (Classical.choose_spec ((Classical.choose_spec (L.tests i)).1 p))

theorem valid_iff (i : I) (x : A) : L.valid i x ↔
    ∀ p, L.relation i p (L.measure i p x) := by
  rw [(Classical.choose_spec (L.tests i)).2 x]
  apply forall_congr'
  intro p
  exact (congrFun (Classical.choose_spec (Classical.choose_spec
    ((Classical.choose_spec (L.tests i)).1 p))) x).to_iff

end LocalSystem

variable (φ : T →+* Q) (b : Basis ι T A)

def extendForm (f : A →ₗ[T] T) : (ι → Q) →ₗ[Q] Q :=
  ∑ i, (LinearMap.proj i : (ι → Q) →ₗ[Q] Q).smulRight (φ (f (b i)))

def put : A ↪ (ι → Q) where
  toFun a i := φ (b.repr a i)
  inj' := by
    intro a c h
    apply b.repr.injective
    ext i
    exact φ.injective (congrFun h i)

theorem extended (f : A →ₗ[T] T) (x : A) : extendForm φ b f (put φ b x) = φ (f x) := by
  calc
    _ = ∑ i, φ (b.repr x i) * φ (f (b i)) := by
      rw [extendForm,LinearMap.sum_apply]
      rfl
    _ = φ (f (∑ i, b.repr x i • b i)) := by simp only [map_sum,map_smul,smul_eq_mul,map_mul]
    _ = _ := by rw [b.sum_repr]

def extendAction (u : D →ₗ[T] (ι → T)) (g : A →ₗ[T] D) : (ι → Q) →ₗ[Q] (ι → Q) :=
  LinearMap.pi fun i => extendForm φ b ((LinearMap.proj i).comp (u.comp g))

theorem action_put (u : D →ₗ[T] (ι → T)) (g : A →ₗ[T] D) (x : A) :
    extendAction φ b u g (put φ b x) = fun i => φ (u (g x) i) := by
  funext i
  exact extended φ b ((LinearMap.proj i).comp (u.comp g)) x

def extendTag (u : A →ₗ[T] Tag T) : (ι → Q) →ₗ[Q] Tag Q :=
  LinearMap.pi fun i => extendForm φ b ((LinearMap.proj i).comp u)

def lower (x : Tag Q) : Tag T := fun i => Function.invFun φ (x i)

theorem lower_put (u : A →ₗ[T] Tag T) (x : A) :
    lower φ (extendTag φ b u (put φ b x)) = u x := by
  funext i
  have h : extendTag φ b u (put φ b x) i = φ (u x i) :=
    extended φ b ((LinearMap.proj i).comp u) x
  rw [lower,h,Function.leftInverse_invFun φ.injective]

theorem put_range (y : ι → Q) : (∀ i, y i ∈ Set.range φ) ↔ ∃ x, put φ b x = y := by
  constructor
  · intro h
    choose x hx using h
    refine ⟨b.equivFun.symm x,?_⟩
    funext i
    change φ (b.equivFun (b.equivFun.symm x) i) = y i
    rw [LinearEquiv.apply_symm_apply,hx i]
  · rintro ⟨x,rfl⟩ i
    exact ⟨_,rfl⟩

end Transport
#print axioms Transport.extended
#print axioms Transport.put_range
