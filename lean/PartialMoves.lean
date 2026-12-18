import AxisVariance
import WeightedTables
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Transport

/-- A step in either direction along an incidence. The types contain
the marked labels only, so they may vary from point to point. -/
structure Move (A B : Type) where
  run : A → Option B
  inj : ∀ {x y b}, run x = some b → run y = some b → x = y

namespace Move
variable {A B D E : Type}

def stay (A : Type) : Move A A where
  run := some
  inj := fun h k => Option.some.inj (h.trans k.symm)

def thenDo (f : Move A B) (g : Move B D) : Move A D where
  run := fun x => (f.run x).bind g.run
  inj := by
    intro x y d hx hy
    cases ha : f.run x with
    | none => simp [ha] at hx
    | some a =>
      cases hb : f.run y with
      | none => simp [hb] at hy
      | some b =>
        simp only [ha,hb,Option.bind_some] at hx hy
        rw [g.inj hx hy] at ha
        exact f.inj ha hb

infixl:70 " ≫ₘ " => thenDo

variable [Fintype A] [Fintype B] [Fintype D] [Fintype E]
def failed (f : Move A B) := univ.filter (fun a => f.run a = none)
def differs (f g : Move A B) := univ.filter (fun a => f.run a ≠ g.run a)
def loss (f : Move A B) : ℝ := (failed f).card
def gap (f g : Move A B) : ℝ := (differs f g).card

def pulls (f : Move A B) (S : Finset B) :=
  univ.filter fun x => ∃ y ∈ S, f.run x = some y

omit [Fintype B] in
theorem pull_bound (f : Move A B) (S : Finset B) : (pulls f S).card ≤ S.card := by
  have h : ∀ x : ↥(pulls f S), ∃ y : ↥S, f.run x.val = some y.val := by
    intro x
    obtain ⟨y,hy,he⟩ := (mem_filter.mp x.property).2
    exact ⟨⟨y,hy⟩,he⟩
  choose b hb using h
  have hi : Function.Injective b := by
    intro x y he
    apply Subtype.ext
    apply f.inj (hb x)
    rw [he]
    exact hb y
  simpa using Fintype.card_le_of_injective b hi

omit [Fintype D] in
theorem failed_comp (f : Move A B) (g : Move B D) :
    failed (f ≫ₘ g) ⊆ failed f ∪ pulls f (failed g) := by
  intro a ha
  have h := (mem_filter.mp ha).2
  cases he : f.run a with
  | none => exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,he⟩))
  | some b =>
    have hb : g.run b = none := by simpa [thenDo,he] using h
    exact mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_univ _,b,mem_filter.mpr ⟨mem_univ _,hb⟩,he⟩))

omit [Fintype D] in
theorem loss_comp (f : Move A B) (g : Move B D) : loss (f ≫ₘ g) ≤ loss f + loss g := by
  have h := (card_le_card (failed_comp f g)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (pull_bound f (failed g)) _))
  unfold loss
  exact_mod_cast h

omit [Fintype B] in
theorem gap_triangle (f g h : Move A B) : gap f h ≤ gap f g + gap g h := by
  have hs : differs f h ⊆ differs f g ∪ differs g h := by
    intro a ha
    have hn := (mem_filter.mp ha).2
    by_cases he : f.run a = g.run a
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,fun h => hn (he.trans h)⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,he⟩))
  unfold gap
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

omit [Fintype D] [Fintype E] in
theorem sandwich (p : Move A B) (f g : Move B D) (s : Move D E) :
    gap (p ≫ₘ f ≫ₘ s) (p ≫ₘ g ≫ₘ s) ≤ gap f g := by
  have hs : differs (p ≫ₘ f ≫ₘ s) (p ≫ₘ g ≫ₘ s) ⊆ pulls p (differs f g) := by
    intro a ha
    have hn := (mem_filter.mp ha).2
    cases he : p.run a with
    | none => exact False.elim (hn (by simp [thenDo,he]))
    | some b =>
      have hb : f.run b ≠ g.run b := fun h => hn (by simp [thenDo,he,h])
      exact mem_filter.mpr ⟨mem_univ _,b,mem_filter.mpr ⟨mem_univ _,hb⟩,he⟩
  exact Nat.cast_le.mpr ((card_le_card hs).trans (pull_bound _ _))

end Move
open Move

variable {A B D E P : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E] [Fintype P]
variable {a b c : ℝ}

/-- A certificate counting exceptions. -/
def Works (p : A → Prop) (a : ℝ) : Prop :=
  ∃ S : Finset A, (S.card : ℝ) ≤ a ∧ ∀ x, x ∉ S → p x

omit [Fintype A] in
theorem Works.and {p q : A → Prop} (hp : Works p a) (hq : Works q b) :
    Works (fun x => p x ∧ q x) (a+b) := by
  obtain ⟨S,hs,he⟩ := hp
  obtain ⟨T,ht,hf⟩ := hq
  refine ⟨S ∪ T,?_,fun x hx => ⟨he x (fun h => hx (mem_union_left _ h)),
    hf x (fun h => hx (mem_union_right _ h))⟩⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le S T)
  rw [Nat.cast_add] at h
  exact h.trans (add_le_add hs ht)

omit [Fintype A] in
theorem Works.map {p q : A → Prop} (hp : Works p a) (hh : ∀ x, p x → q x) :
    Works q a := by
  obtain ⟨S,hs,he⟩ := hp
  exact ⟨S,hs,fun x hx => hh x (he x hx)⟩

omit [Fintype B] in
theorem Works.pull {q : B → Prop} (f : Move A B) (hq : Works q b) :
    Works (fun x => ∃ y, f.run x = some y ∧ q y) (f.loss+b) := by
  obtain ⟨S,hs,he⟩ := hq
  refine ⟨f.failed ∪ f.pulls S,?_,?_⟩
  · have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le f.failed (f.pulls S))
    rw [Nat.cast_add] at hh
    exact hh.trans (add_le_add le_rfl ((Nat.cast_le.mpr (f.pull_bound S)).trans hs))
  intro x hx
  cases hf : f.run x with
  | none => exact False.elim (hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hf⟩)))
  | some y =>
    exact ⟨y,rfl,he y (fun hy =>
      hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y,hy,hf⟩)))⟩

omit [Fintype B] in
theorem exists_move (f : Move A B) : Works (fun x => ∃ y, f.run x = some y) f.loss := by
  refine ⟨f.failed,le_rfl,?_⟩
  intro x hx
  cases h : f.run x with
  | none => exact False.elim (hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  | some y => exact ⟨y,rfl⟩

omit [Fintype B] [Fintype D] in
theorem side (r : Move P A) (s : Move A B) (t : Move A D) :
    Works (fun p => ∃ x, r.run p = some x ∧ (∃ y, s.run x = some y) ∧
      (∃ z, t.run x = some z)) (r.loss + (s.loss + t.loss)) :=
  Works.pull r ((exists_move s).and (exists_move t))

omit [Fintype B] [Fintype P] in
theorem rectangle {p : P → Prop} (f g : Move A B) (r : Move A D) (s : Move D P)
    (hp : Works p a) (he : ∀ x y, (r ≫ₘ s).run x = some y → p y → f.run x = g.run x) :
    f.gap g ≤ r.loss + s.loss + a := by
  obtain ⟨S,hs,hh⟩ := Works.pull (r ≫ₘ s) hp
  have hi : f.differs g ⊆ S := by
    intro x hx
    by_contra hn
    obtain ⟨y,hy,hp'⟩ := hh x hn
    exact (mem_filter.mp hx).2 (he x y hy hp')
  exact (Nat.cast_le.mpr (card_le_card hi)).trans (hs.trans
    (add_le_add (Move.loss_comp r s) le_rfl))

omit [Fintype B] [Fintype D] in
/-- One swap under a common prefix and suffix. The lifting leg has
two incidences and each side contributes three. -/
theorem swap_bound {L₁ L₂ L₃ L₄ U V : Type}
    [Fintype L₁] [Fintype L₂] [Fintype L₃] [Fintype L₄]
    (pre : Move E A) (post : Move B D) (f g : Move A B) (r : Move A L₁) (s : Move L₁ P)
    (l₁ : Move P L₁) (a₁ : Move L₁ A) (u₁ : Move L₁ U)
    (l₂ : Move P L₂) (u₂ : Move L₂ U) (b₂ : Move L₂ B)
    (l₃ : Move P L₃) (a₃ : Move L₃ A) (v₃ : Move L₃ V)
    (l₄ : Move P L₄) (v₄ : Move L₄ V) (b₄ : Move L₄ B)
    (he : ∀ x y, (r ≫ₘ s).run x = some y →
      (∃ z, l₁.run y = some z ∧ (∃ w, a₁.run z = some w) ∧ ∃ w, u₁.run z = some w) →
      (∃ z, l₂.run y = some z ∧ (∃ w, u₂.run z = some w) ∧ ∃ w, b₂.run z = some w) →
      (∃ z, l₃.run y = some z ∧ (∃ w, a₃.run z = some w) ∧ ∃ w, v₃.run z = some w) →
      (∃ z, l₄.run y = some z ∧ (∃ w, v₄.run z = some w) ∧ ∃ w, b₄.run z = some w) →
      f.run x = g.run x) :
    (pre ≫ₘ f ≫ₘ post).gap (pre ≫ₘ g ≫ₘ post) ≤ r.loss + s.loss +
      ((l₁.loss+(a₁.loss+u₁.loss)) + (l₂.loss+(u₂.loss+b₂.loss)) +
      ((l₃.loss+(a₃.loss+v₃.loss)) + (l₄.loss+(v₄.loss+b₄.loss)))) := by
  apply (sandwich pre f g post).trans
  apply rectangle f g r s (((side l₁ a₁ u₁).and (side l₂ u₂ b₂)).and
    ((side l₃ a₃ v₃).and (side l₄ v₄ b₄)))
  exact fun x y h hh => he x y h hh.1.1 hh.1.2 hh.2.1 hh.2.2

#print axioms swap_bound
end Transport
