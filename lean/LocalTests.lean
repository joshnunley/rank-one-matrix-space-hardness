import Sites
open Shortening Transport Module Finset
open scoped Classical
noncomputable section
namespace Outer
variable {T A ι : Type} [Field T] [AddCommGroup A] [Module T A] [Fintype ι]
    {m n : ℕ} {P Q : A → Prop}

theorem indexed (g : ι → A → Prop) (h : ∀ i, SmallTest T (g i))
    (he : ∀ x, P x ↔ ∀ i, g i x) (hc : Fintype.card ι = n) : LocalTests T n P := by
  let e : Fin n ≃ ι := Fintype.equivOfCardEq (by rw [hc,Fintype.card_fin])
  refine ⟨g ∘ e,fun i => h _,?_⟩
  intro a
  rw [he]
  exact e.surjective.forall

theorem together (hp : LocalTests T m P) (hq : LocalTests T n Q) :
    LocalTests T (m+n) (fun a => P a ∧ Q a) := by
  obtain ⟨p,hs,he⟩ := hp
  obtain ⟨q,ht,hf⟩ := hq
  apply indexed (Sum.elim p q)
  · rintro (i|i)
    · exact hs i
    · exact ht i
  · intro x
    rw [he,hf]
    exact ⟨fun h i => by cases i with
      | inl i => exact h.1 i
      | inr i => exact h.2 i,
      fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩⟩
  · simp

theorem vacant (T A : Type) [Field T] [AddCommGroup A] [Module T A] (n : ℕ) :
    LocalTests T n (fun _ : A => True) :=
  ⟨fun _ _ => True,fun _ => ⟨0,fun _ => True,rfl⟩,by simp⟩

theorem linear_tests [FiniteDimensional T A] (W : Submodule T A) :
    LocalTests T (finrank T A) (fun a => a ∈ W) := by
  obtain ⟨p,hp⟩ := project_out W
  let b := finBasis T A
  let f := b.equivFun.toLinearMap.comp p
  refine ⟨fun i a => f a i = 0,fun i =>
    ⟨LinearMap.pi fun _ => (LinearMap.proj i).comp f,fun z => z 0 = 0,rfl⟩,fun a => ?_⟩
  change a ∈ W ↔ ∀ i, f a i = 0
  rw [← hp]
  constructor
  · intro h i
    change b.equivFun (p a) i = 0
    rw [h,map_zero]; rfl
  intro h
  apply b.equivFun.injective
  rw [map_zero]
  exact funext h

variable {s B w h : ℕ}

def pointSpace (T : Type) [Field T] (s B w : ℕ) : Submodule T (Label T s B w) where
  carrier := {a | SparsePoint a}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro a b ha hb j k i h
    change a j k i + b j k i = 0
    rw [ha j k i h,hb j k i h,add_zero]
  smul_mem' := by
    intro r a ha j k i h
    change r • a j k i = 0
    rw [ha j k i h,smul_zero]

def flat (h : ℕ) (S : Set (Fin s)) (a : Label T s B w) :=
  ∀ j ∈ S, ∀ t u, lineValue h a t j = lineValue h a u j

def lineSpace (T : Type) [Field T] (B w h : ℕ) (S : Set (Fin s)) :
    Submodule T (Label T s B w) where
  carrier := {a | Padded a ∧ flat h S a}
  zero_mem' := ⟨fun _ _ _ _ => rfl,by
    intro j _ t u
    simp [lineValue,sectionAt,series,orient,cell]⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨?_,?_⟩
    · intro j k i hi
      change a j k i + b j k i = 0
      rw [ha _ _ _ hi,hb _ _ _ hi,add_zero]
    intro j hj t u
    have he (z : T) : lineValue h (a+b) z j = lineValue h a z j + lineValue h b z j := by
      simp [lineValue,sectionAt,series,orient,cell,add_mul,sum_add_distrib]
    rw [he,he,ha' j hj t u,hb' j hj t u]
  smul_mem' := by
    rintro r a ⟨ha,hf⟩
    refine ⟨?_,?_⟩
    · intro j k i hi
      change r • a j k i = 0
      rw [ha _ _ _ hi,smul_zero]
    intro j hj t u
    have he (z : T) : lineValue h (r • a) z j = r • lineValue h a z j := by
      simp [lineValue,sectionAt,series,orient,cell,← Finset.smul_sum]
    rw [he,he,hf j hj t u]

theorem label_dim : finrank T (Label T s B w) = s*((B+1)*((B+1)*w)) := by
  simp [Label,finrank_pi_fintype]

theorem output_dim : finrank T (Output T s B w h) = s*((B+1)*(w + (B+1)*h)) := by
  simp [Output,finrank_pi_fintype]

end Outer
#print axioms Outer.linear_tests
#print axioms Outer.lineSpace
#print axioms Outer.label_dim
