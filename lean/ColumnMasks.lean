import CommonConstruction
open Module Finset TableCode Shortening Transport AxisFit DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer
variable {T Q F E I : Type} [Field T] [Field Q] [Field F] [Field E] [Fintype I]
  {n t : ℕ}

structure Test (T I : Type) where
  s : Bool
  t : Bool
  u : Bool
  weight : (Fin 3 → I) → T
  target : T

def Test.pass (r : Test T I) (C : ClauseSet I) :=
  (∑ x ∈ univ.filter (uses C r.s r.t r.u), r.weight x) = r.target

theorem Query.normalize (r : Query T I) :
    ∃ z : Test T I, ∀ C : ClauseSet I, r.eval C ↔ z.pass C := by
  obtain ⟨a,b,h⟩ := r.linear
  refine ⟨⟨r.s,r.t,r.u,fun x => r.weight x*a,b⟩,?_⟩
  intro C
  rw [Query.eval,h,Finset.sum_mul]
  exact Iff.rfl

def keep (D : Submodule F (Word F n)) (P : Fin n → Prop) : Submodule F (Word F n) where
  carrier := {v | v ∈ D ∧ ∀ i, ¬P i → v i = 0}
  zero_mem' := ⟨D.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro v w ⟨hv,h1⟩ ⟨hw,h2⟩
    exact ⟨D.add_mem hv hw,fun i hi => by simp [h1 i hi,h2 i hi]⟩
  smul_mem' := by
    rintro c v ⟨hv,h1⟩
    exact ⟨D.smul_mem _ hv,fun i hi => by simp [h1 i hi]⟩

def columns (L : Submodule F (Square F n)) (P : Fin n → Prop) : Submodule F (Square F n) where
  carrier := {M | M ∈ L ∧ ∀ i, ¬P i → ∀ j, M j i = 0}
  zero_mem' := ⟨L.zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro v w ⟨hv,h1⟩ ⟨hw,h2⟩
    exact ⟨L.add_mem hv hw,fun i hi j => by simp [h1 i hi,h2 i hi]⟩
  smul_mem' := by
    rintro c v ⟨hv,h1⟩
    exact ⟨L.smul_mem _ hv,fun i hi j => by simp [h1 i hi]⟩

theorem columns_eq [Algebra F E] (D : Submodule F (Word F n)) (P : Fin n → Prop)
    (γ : E) (b : ℕ) :
    columns (space D γ b) P = space (keep D P) γ b := by
  ext M
  constructor
  · rintro ⟨⟨hr,hc⟩,h⟩
    exact ⟨fun j => ⟨hr j,fun i hi => h i hi j⟩,hc⟩
  rintro ⟨hr,hc⟩
  exact ⟨⟨fun j => (hr j).1,hc⟩,fun i hi j => (hr j).2 i hi⟩

namespace Template
variable (H : Template T I Q)

def fixedChecks : Checks H.shape.I H.shape.V H.shape.J H.shape.V :=
  { H.shape.checks with predicates := fun _ => ∅ }

theorem mask (h : H.Single) (e : H.shape.I × H.shape.V ≃ Fin n) :
    ∃ r : Fin n → Test T I, ∀ C : ClauseSet I, ∀ (F : Type) [Field F],
      code F e (H.stage C).checks =
        keep (code F e H.fixedChecks) (fun i => (r i).pass C) := by
  choose q hq using h
  choose r hr using fun i x => (q i x).normalize
  let z (j : Fin n) := r (e.symm j).1 (e.symm j).2
  refine ⟨z,?_⟩
  intro C F f
  have he (i : H.shape.I) (a : H.shape.V) :
      (H.stage C).checks.allowed i a ↔ (z (e (i,a))).pass C := by
    unfold z
    rw [e.symm_apply_apply]
    exact (hq i a C).trans (hr i a C)
  ext v
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨⟨?_,h2⟩,?_⟩
    · intro i a hn
      exact (hn (fun p hp => False.elim hp)).elim
    intro j
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective j
    exact fun hn => h1 i a (mt (he i a).mp hn)
  rintro ⟨⟨_,h2⟩,h1⟩
  exact ⟨fun i a hn => h1 (e (i,a)) (mt (he i a).mpr hn),h2⟩

end Template
end Outer
#print axioms Outer.Template.mask
#print axioms Outer.columns_eq
