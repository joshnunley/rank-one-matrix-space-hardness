import DistanceRank

/-!
Weighted tables in Hair & Sahai, §8.1. These lemmas concern Hamming
support and projection. The coefficient field is independent of the
finite label sets. Cancellation in a nonsingleton fiber is allowed.
-/
noncomputable section
open scoped Classical
namespace WeightedTables
open Finset

variable {K A B C : Type*} [Field K] [Fintype A] [Fintype B] [Fintype C]

def supp (x : A → K) := univ.filter (fun a => x a ≠ 0)

@[simp] theorem mem_supp {x : A → K} {a : A} : a ∈ supp x ↔ x a ≠ 0 := by
  simp [supp]

def Δ (x y : A → K) := (supp (x-y)).card

@[simp] theorem mem_dif {x y : A → K} {a : A} :
    a ∈ supp (x-y) ↔ x a ≠ y a := by
  simp [Pi.sub_apply, sub_ne_zero]

theorem triangle (x y z : A → K) : Δ x z ≤ Δ x y + Δ y z := by
  refine le_trans (card_le_card ?_) (card_union_le (supp (x-y)) (supp (y-z)))
  intro a ha
  apply mem_union.mpr
  by_cases h : x a = y a
  · exact Or.inr (mem_dif.mpr fun e => mem_dif.mp ha (h.trans e))
  · exact Or.inl (mem_dif.mpr h)

theorem size_le (x y : A → K) : (supp x).card ≤ (supp y).card + Δ x y := by
  refine le_trans (card_le_card ?_) (card_union_le (supp y) (supp (x-y)))
  intro a ha
  by_cases h : x a = y a
  · exact mem_union.mpr (Or.inl (mem_supp.mpr (h ▸ mem_supp.mp ha)))
  · exact mem_union.mpr (Or.inr (mem_dif.mpr h))

variable (f : A → B)
def push (x : A → K) (b : B) : K := ∑ a, if f a = b then x a else 0

omit [Fintype B] in
theorem push_sub (x y : A → K) : push f (x-y) = push f x - push f y := by
  funext b
  simp only [push, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

omit [Fintype C] in
theorem push_comp (g : B → C) (x : A → K) :
    push g (push f x) = push (g ∘ f) x := by
  funext c
  unfold push
  rw [← Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq]
  simp

theorem support_image (x : A → K) : supp (push f x) ⊆ (supp x).image f := by
  intro b hb
  by_contra h
  apply mem_supp.mp hb
  apply Finset.sum_eq_zero
  intro a _
  split
  · next he =>
    by_contra ha
    exact h (mem_image.mpr ⟨a, mem_supp.mpr ha, he⟩)
  · rfl

theorem contraction (x : A → K) : (supp (push f x)).card ≤ (supp x).card :=
  le_trans (Finset.card_le_card (support_image f x)) card_image_le

theorem distance_contraction (x y : A → K) : Δ (push f x) (push f y) ≤ Δ x y := by
  unfold Δ
  rw [← push_sub]
  exact contraction f (x-y)

def single (x : A → K) : Finset A :=
  (supp x).filter (fun a => ∀ z ∈ supp x, f z = f a → z = a)

def collisions (x : A → K) := supp x \ single f x

omit [Fintype B] in
theorem single_inj (x : A → K) : Set.InjOn f ↑(single f x) := by
  intro a ha b hb he
  exact (mem_filter.mp hb).2 a (mem_filter.mp ha).1 he

omit [Fintype B] in
theorem survives {x : A → K} {a : A} (h : a ∈ single f x) :
    push f x (f a) = x a := by
  unfold push
  rw [sum_eq_single a]
  · simp
  · intro z _ hz
    by_cases he : f z = f a
    · rw [if_pos he]
      by_contra hs
      exact hz ((mem_filter.mp h).2 z (mem_supp.mpr hs) he)
    · exact if_neg he
  · simp

omit [Fintype B] in
theorem single_count (x : A → K) :
    (collisions f x).card + (single f x).card = (supp x).card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

theorem survivors (x : A → K) :
    (supp x).card ≤ (supp (push f x)).card + (collisions f x).card := by
  have h : (single f x).card ≤ (supp (push f x)).card := by
    apply card_le_card_of_injOn f _ (single_inj f x)
    intro a ha
    exact mem_supp.mpr (by rw [survives f ha]; exact mem_supp.mp (mem_filter.mp ha).1)
  have := single_count f x
  omega

/-- Label a has a singleton partner on the other side of a
comparison. The coefficients agree as well as the projected labels. -/
def matched (g : C → B) (x : A → K) (y : C → K) :=
  (single f x).filter (fun a => ∃ c ∈ single g y, g c = f a ∧ y c = x a)

omit [Fintype B] in
theorem partial_matching (g : C → B) (x : A → K) (y : C → K) :
    ∃ e : ↥(matched f g x y) ≃ ↥(matched g f y x),
      ∀ a, g (e a) = f a ∧ y (e a) = x a := by
  have ex (a : ↥(matched f g x y)) :
      ∃ c : ↥(matched g f y x), g c = f a ∧ y c = x a := by
    obtain ⟨ha,c,hc,he,hw⟩ := mem_filter.mp a.property
    exact ⟨⟨c, mem_filter.mpr ⟨hc,a,ha,he.symm,hw.symm⟩⟩,he,hw⟩
  choose e h using ex
  have hbij : Function.Bijective e := by
    constructor
    · intro a d had
      apply Subtype.ext
      apply single_inj f x (mem_filter.mp a.property).1 (mem_filter.mp d.property).1
      rw [← (h a).1, ← (h d).1, had]
    · intro c
      obtain ⟨hc,a,ha,he,hw⟩ := mem_filter.mp c.property
      let a' : ↥(matched f g x y) := ⟨a, mem_filter.mpr ⟨ha,c,hc,he.symm,hw.symm⟩⟩
      refine ⟨a', Subtype.ext ?_⟩
      apply single_inj g y (mem_filter.mp (e a').property).1 hc
      exact (h a').1.trans he
  exact ⟨Equiv.ofBijective e hbij,h⟩

/-- Weighted unmatched-label bound from the first step of Lemma 4.1. -/
theorem matching_bound (g : C → B) (x : A → K) (y : C → K) :
    (supp x).card ≤ (matched f g x y).card + (collisions f x).card +
      (collisions g y).card + Δ (push f x) (push g y) := by
  let U := single f x \ matched f g x y
  have hu : U.image f ⊆ (collisions g y).image g ∪ supp (push f x - push g y) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨hs,hm⟩ := mem_sdiff.mp ha
    by_cases he : push f x (f a) = push g y (f a)
    · rw [survives f hs] at he
      have hne : f a ∈ supp (push g y) :=
        mem_supp.mpr (he ▸ mem_supp.mp (mem_filter.mp hs).1)
      obtain ⟨c,hc,hfa⟩ := mem_image.mp (support_image g y hne)
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨c, mem_sdiff.mpr ⟨hc, ?_⟩, hfa⟩))
      intro hsc
      apply hm
      refine mem_filter.mpr ⟨hs,c,hsc,hfa,?_⟩
      rw [← survives g hsc, hfa, ← he]
    · exact mem_union.mpr (Or.inr (mem_dif.mpr he))
  have hi : Set.InjOn f ↑U := fun _ ha _ hb => single_inj f x
    (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
  have hle : U.card ≤ (collisions g y).card + Δ (push f x) (push g y) := by
    rw [← card_image_of_injOn hi]
    exact (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right card_image_le _))
  have hU : U.card + (matched f g x y).card = (single f x).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := single_count f x
  omega

/-- Restrict coefficients without changing the alphabet. -/
def keep (S : Finset A) (x : A → K) (a : A) : K := if a ∈ S then x a else 0

theorem removal (x : A → K) (S : Finset A) (hs : S ⊆ supp x) :
    Δ x (keep S x) + S.card = (supp x).card := by
  have he : supp (x - keep S x) = supp x \ S := by
    ext a
    rw [mem_dif, mem_sdiff, mem_supp]
    by_cases ha : a ∈ S <;> simp [keep, ha]
  unfold Δ
  rw [he, card_sdiff_add_card_eq_card hs]

/-- Cancelling a partial matching is valid even if additional
coefficients project onto some of the matched images. -/
theorem cancellation (x : A → K) (y : B → K) (S : Finset A)
    (hs : S ⊆ supp x) (hi : Set.InjOn f ↑S)
    (hw : ∀ a ∈ S, x a = y (f a)) :
    Δ (push f x) y + 2*S.card ≤ (supp x).card + (supp y).card := by
  have him : S.image f ⊆ supp y := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    apply mem_supp.mpr
    rw [← hw a ha]
    exact mem_supp.mp (hs ha)
  have he : push f (keep S x) = keep (S.image f) y := by
    funext b
    have hp : push f (keep S x) b = ∑ a ∈ S, if f a = b then x a else 0 := by
      unfold push keep
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (fun a _ ha => by simp [ha])]
      exact Finset.sum_congr rfl fun a ha => by simp [ha]
    rw [hp]
    by_cases hb : b ∈ S.image f
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      rw [sum_eq_single a, if_pos rfl, hw a ha, keep,
        if_pos (mem_image.mpr ⟨a, ha, rfl⟩)]
      · intro z hz he
        exact if_neg (fun h => he (hi hz ha h))
      · exact fun h => (h ha).elim
    · rw [keep, if_neg hb]
      exact sum_eq_zero fun a ha => if_neg (fun e => hb (mem_image.mpr ⟨a,ha,e⟩))
  have hsx := removal x S hs
  have hsy := removal y _ him
  rw [card_image_of_injOn hi] at hsy
  have ht := triangle (push f x) (push f (keep S x)) y
  have hd := distance_contraction f x (keep S x)
  have hsym : Δ (push f (keep S x)) y = Δ y (keep (S.image f) y) := by
    rw [he]
    unfold Δ
    congr 1
    ext b
    rw [mem_dif, mem_dif, ne_comm]
  omega

/-- Version used in §8.1 when at most d extension labels fail. -/
theorem third_comparison (x : A → K) (y : B → K) (S : Finset A)
    (hs : S ⊆ supp x) (hi : Set.InjOn f ↑S)
    (hw : ∀ a ∈ S, x a = y (f a)) {d : ℕ}
    (hf : (supp x).card ≤ S.card + d) :
    Δ (push f x) y + (supp x).card ≤ (supp y).card + 2*d := by
  have := cancellation f x y S hs hi hw
  omega

omit [Fintype B] in
/-- Predicate violations commute with projection whenever the
predicate can be read from the projected label. -/
theorem predicate_push (x : A → K) (bad : Finset B) :
    push f (keep (univ.filter (fun a => f a ∈ bad)) x) = keep bad (push f x) := by
  funext b
  unfold keep push
  split
  · next h =>
    refine sum_congr rfl fun a _ => ?_
    by_cases he : f a = b <;> simp [he,h]
  · next h =>
    refine sum_eq_zero fun a _ => ?_
    by_cases he : f a = b <;> simp [he,h]

/-- Abstract form of (8), with µ = c / d. Counting lost labels
suffices even for arbitrary signed field coefficients. -/
theorem comparison {I : Type*} [Fintype I] [Nonempty I]
    (π : I → A → B) (x y : A → K) {c d z : ℕ}
    (hl : d * (∑ i, (collisions (π i) (x-y)).card) ≤
        Fintype.card I * (c * Δ x y))
    (hz : ∀ i, Δ (push (π i) x) (push (π i) y) ≤ z) :
    d * Δ x y ≤ d * z + c * Δ x y := by
  have hp (i : I) : Δ x y ≤ z + (collisions (π i) (x-y)).card := by
    have he := survivors (π i) (x-y)
    rw [push_sub] at he
    exact he.trans (Nat.add_le_add_right (hz i) _)
  have he := Finset.sum_le_sum (s := univ) (fun i _ => hp i)
  rw [sum_add_distrib, sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul] at he
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I))
  calc
    _ = d * (Fintype.card I * Δ x y) := by ring
    _ ≤ d * (Fintype.card I * z + ∑ i, (collisions (π i) (x-y)).card) :=
      Nat.mul_le_mul_left _ he
    _ = Fintype.card I * (d * z) + d * ∑ i, (collisions (π i) (x-y)).card := by ring
    _ ≤ _ := by rw [Nat.mul_add (Fintype.card I) (d*z)]; exact Nat.add_le_add_left hl _

/-- Recover the pointwise constant of Lemma 4.1 from a mean error
estimate. The N projections omit the fixed index. B bounds µM and
the chosen list has mean error at most 18B + 5e on all N+1 indices.
The excluded index contributes nonnegative error. -/
theorem mean_to_pointwise {I : Type*} [Fintype I] [Nonempty I]
    (π : I → A → B) (x y : A → K) {budget e : ℕ} (err : I → ℕ)
    (hc : 10 * (∑ i, (collisions (π i) (x-y)).card) ≤ Fintype.card I * Δ x y)
    (hz : ∀ i, Δ (push (π i) x) (push (π i) y) ≤ err i + e)
    (hm : ∑ i, err i ≤ (Fintype.card I + 1) * (18*budget + 5*e)) :
    Δ x y ≤ 64*(budget + e) := by
  have h (i : I) : Δ x y ≤ err i + e + (collisions (π i) (x-y)).card := by
    have he := survivors (π i) (x-y)
    rw [push_sub] at he
    exact he.trans (Nat.add_le_add_right (hz i) _)
  have he := Finset.sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    smul_eq_mul, smul_eq_mul] at he
  have hi : 0 < Fintype.card I := Fintype.card_pos
  have hm' := hm.trans (Nat.mul_le_mul_right _ (show Fintype.card I + 1 ≤
    2 * Fintype.card I by omega))
  apply Nat.le_of_mul_le_mul_left _ hi
  nlinarith only [he, hm', hc, Nat.zero_le (Fintype.card I * budget),
    Nat.zero_le (Fintype.card I * e)]

end WeightedTables

#print axioms WeightedTables.push_comp
#print axioms WeightedTables.partial_matching
#print axioms WeightedTables.matching_bound
#print axioms WeightedTables.third_comparison
#print axioms WeightedTables.comparison
#print axioms WeightedTables.predicate_push
#print axioms WeightedTables.mean_to_pointwise
