import PolynomialGap
open Finset Shortening Transport AxisFit
open scoped Classical
noncomputable section
namespace Outer

/-- A single weighted sum of clause bits of a specified sign pattern,
followed by a lookup on the base field. -/
structure Query (T I : Type) [Field T] where
  s : Bool
  t : Bool
  u : Bool
  weight : (Fin 3 → I) → T
  accept : T → Prop
  linear : ∃ a b : T, ∀ z, accept z ↔ z*a = b

variable {T I Q A ι : Type} [Field T] [Field Q] [Fintype I]
    [AddCommGroup A] [Module Q A] {n m : ℕ}

def Query.eval (r : Query T I) (C : ClauseSet I) :=
  r.accept (∑ x ∈ univ.filter (uses C r.s r.t r.u), r.weight x)

def Query.fixed (P : Prop) : Query T I :=
  ⟨false,false,false,fun _ => 0,fun _ => P,by
    by_cases h : P
    · exact ⟨0,0,by simp [h]⟩
    exact ⟨0,1,by simp [h]⟩⟩

structure Detector (T I Q A : Type) [Field T] [Field Q] [AddCommGroup A] [Module Q A] where
  read : A →ₗ[Q] Tag Q
  ask : Tag Q → Query T I

def Detector.eval (d : Detector T I Q A) (C : ClauseSet I) (a : A) :=
  (d.ask (d.read a)).eval C

def Shared (T Q : Type) [Field T] [Field Q] [Module Q A]
    (n : ℕ) (P : ClauseSet I → A → Prop) :=
  ∃ f : Fin n → Detector T I Q A, ∀ C a, P C a ↔ ∀ k, (f k).eval C a

theorem shared_const {P : A → Prop} (hp : LocalTests Q n P) :
    Shared T Q n (fun _ : ClauseSet I => P) := by
  obtain ⟨f,hg,h⟩ := hp
  choose g R hR using hg
  refine ⟨fun k => ⟨g k,fun z => Query.fixed (R k z)⟩,?_⟩
  intro C a
  refine (h a).trans ?_
  apply forall_congr'
  intro k
  rw [hR]
  exact Iff.rfl

theorem shared_index [Fintype ι] {P : ClauseSet I → A → Prop} (g : ι → Detector T I Q A)
    (he : ∀ C a, P C a ↔ ∀ i, (g i).eval C a) (hc : Fintype.card ι = n) :
    Shared T Q n P := by
  let e : Fin n ≃ ι := Fintype.equivOfCardEq (by rw [hc,Fintype.card_fin])
  refine ⟨g ∘ e,?_⟩
  intro C a
  rw [he]
  exact e.surjective.forall

theorem shared_pair {P R : ClauseSet I → A → Prop} (hp : Shared T Q m P) (hr : Shared T Q n R) :
    Shared T Q (m+n) (fun C a => P C a ∧ R C a) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hr
  apply shared_index (Sum.elim f g)
  · intro C x
    rw [hf,hg]
    exact ⟨fun h i => by cases i with
      | inl i => exact h.1 i
      | inr i => exact h.2 i,
      fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩⟩
  · simp

namespace Address
variable {b : ℕ} (E : Address T I b)

def lookup (φ : Poly T (3*b) →+* T) (j : Eqn) (y : Tag T) : Query T I :=
  match j with
  | .clause s t u =>
    ⟨s,t,u,fun x => φ (indicator E.box id (E.slot x)),
      fun z => z * bad s (y 0) * bad t (y 1) * bad u (y 2) - y 3 = 0,
      ⟨bad s (y 0)*bad t (y 1)*bad u (y 2),y 3,by intro z; simp only [sub_eq_zero,mul_assoc]⟩⟩
  | j => Query.fixed
      (E.expression (fun _ _ _ _ _ _ => False) φ j (fun i => y i.castSucc) - y 3 = 0)

theorem lookup_exact (φ : Poly T (3*b) →+* T) (j : Eqn) (y : Tag T) (C : ClauseSet I) :
    (E.lookup φ j y).eval C ↔
    E.expression C φ j (fun i => y i.castSucc) - y 3 = 0 := by
  cases j with
  | clause s t u =>
    simp only [lookup,Query.eval,expression,select,map_sum]
    exact Iff.rfl
  | _ => exact Iff.rfl

end Address
end Outer
#print axioms Outer.shared_pair
#print axioms Outer.Address.lookup_exact
