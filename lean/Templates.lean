import CommonTests
open Module Finset TableCode Shortening Transport AxisFit
open scoped Classical
noncomputable section
namespace Outer
/-- A family of stages sharing all the linear maps. Each local
predicate depends on the input through one weighted sum. -/
structure Template (T I Q : Type) [Field T] [Field Q] where
  shape : Stage Q
  rule : shape.P → Detector T I Q shape.V

def blank (I : Type) : ClauseSet I := fun _ _ _ _ _ _ => False

variable {T I Q A : Type} [Field T] [Field Q] [Fintype I] [AddCommGroup A] [Module Q A]

theorem fixed_detector {f : A → Prop} (hf : SmallTest Q f) :
    ∃ d : Detector T I Q A, ∀ (C : ClauseSet I), d.eval C = f := by
  obtain ⟨g,P,rfl⟩ := hf
  exact ⟨⟨g,fun z => Query.fixed (P z)⟩,fun _ => rfl⟩

namespace Template
variable (H : Template T I Q)

def stage (C : ClauseSet I) : Stage Q :=
  { H.shape with code := { H.shape.code with
    test := fun p => (H.rule p).eval C
    small := fun p => ⟨(H.rule p).read,fun z => ((H.rule p).ask z).eval C,rfl⟩ } }

theorem allowed (C : ClauseSet I) (i : H.shape.I) (a : H.shape.V) :
    (H.stage C).checks.allowed i a ↔
      ∀ p : H.shape.P, H.shape.code.atNode p = i → (H.rule p).eval C a := by
  constructor
  · exact fun h p hp => h _ ⟨p,hp,rfl⟩
  rintro h _ ⟨p,hp,rfl⟩
  exact h p hp

theorem size_eq (C : ClauseSet I) :
    (H.stage C).width = H.shape.width ∧ (H.stage C).count = H.shape.count ∧
    (H.stage C).tables = H.shape.tables := ⟨rfl,rfl,rfl⟩

end Template
end Outer
#print axioms Outer.Template.allowed
#print axioms Outer.Template.size_eq
