import LiftField
open Module TableCode Shortening Finset
open scoped Classical BigOperators
noncomputable section
namespace Transport.LocalSystem
variable {T Q I A J D ι : Type} [Field T] [Field Q] [AddCommGroup A] [Module T A]
  [AddCommGroup D] [Module T D] [Fintype ι] {N : ℕ}
  (L : LocalSystem T I A J D N) (φ : T →+* Q) (b : Basis ι T A) (u : D →ₗ[T] (ι → T))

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

abbrev TestIndex (ι : Type) (N : ℕ) := ι ⊕ Fin N

def testAt (i : I) : TestIndex ι N → (ι → Q) → Prop
  | .inl j => fun y => y j ∈ Set.range φ
  | .inr p => fun y => L.relation i p (lower φ (extendTag φ b (L.measure i p) y))

def program : Program Q (ι → Q) (Tag Q) I J (I × TestIndex ι N) where
  loc := L.loc
  output j c := extendAction φ b u (L.output j c)
  atNode p := p.1
  test p := L.testAt φ b p.1 p.2
  small := by
    rintro ⟨i,j|p⟩
    · exact ⟨LinearMap.pi fun _ => LinearMap.proj j,fun a => a 0 ∈ Set.range φ,rfl⟩
    · exact ⟨extendTag φ b (L.measure i p), L.relation i p ∘ lower φ,rfl⟩

theorem passes (i : I) (y : ι → Q) :
    (L.program φ b u).system.allowed i y ↔ ∀ p, L.testAt φ b i p y := by
  constructor
  · intro h p
    exact h _ ⟨(i,p),rfl,rfl⟩
  · rintro h _ ⟨⟨i,p⟩,rfl,rfl⟩
    exact h p

def conversion (hu : Function.Injective u) : Recode L.checks (L.program φ b u).system where
  input := put φ b
  output := ⟨fun x i => φ (u x i),fun _ _ h => hu (funext fun i => φ.injective (congrFun h i))⟩
  left := rfl
  right := rfl
  allowed := by
    intro i y
    rw [L.passes]
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := (put_range φ b y).mp (fun j => h (.inl j))
      refine ⟨x,(L.passing _ _).mpr ((L.valid_iff _ _).mpr fun p => ?_),rfl⟩
      have ht := h (.inr p)
      rw [testAt,lower_put] at ht
      exact ht
    · rintro ⟨x,hx,rfl⟩ (j|p)
      · exact ⟨_,rfl⟩
      simp only [testAt,lower_put]
      exact (L.valid_iff _ _).mp ((L.passing _ _).mp hx) p
  lhs j a _ := action_put φ b u (L.output j false) a
  rhs j a _ := action_put φ b u (L.output j true) a

theorem bounded : Bounded (L.program φ b u).system (Fintype.card ι + N) := by
  intro i
  refine ⟨univ.image (L.testAt φ b i),card_image_le.trans ?_,?_⟩
  · simp [TestIndex]
  intro f
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact ⟨(i,p),rfl,rfl⟩
  · rintro ⟨⟨i,p⟩,rfl,rfl⟩
    exact mem_image.mpr ⟨p,mem_univ _,rfl⟩

variable [Fintype Q] [Fintype I] [Fintype J] [Nonempty I]

def stage : Stage Q where
  I := I
  J := J
  P := I × TestIndex ι N
  V := ι → Q
  fi := inferInstance
  fj := inferInstance
  fp := inferInstance
  fv := inferInstance
  ni := inferInstance
  add := inferInstance
  modK := inferInstance
  code := L.program φ b u

theorem width : (L.stage φ b u).width = Fintype.card ι := finrank_pi Q

theorem count : (L.stage φ b u).count =
    Fintype.card I + Fintype.card J + Fintype.card I * (Fintype.card ι + N) := by
  change Fintype.card I + Fintype.card J + Fintype.card (I × (ι ⊕ Fin N)) = _
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]

end Transport.LocalSystem
#print axioms Transport.LocalSystem.conversion
#print axioms Transport.LocalSystem.bounded
#print axioms Transport.LocalSystem.count
