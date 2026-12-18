import Prescription
open Finset WeightedTables Reconstruction
open scoped Classical BigOperators
noncomputable section
namespace Transport

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]

/-- A partial bijection specified by its graph, indexed by D. -/
def graph (a : D ↪ A) (b : D ↪ B) : Move A B where
  run x := if h : x ∈ Set.range a then some (b (Classical.choose h)) else none
  inj := by
    intro x y z hx hy
    split at hx
    · next h =>
      split at hy
      · next k =>
        have he := b.injective (Option.some.inj (hx.trans hy.symm))
        exact (Classical.choose_spec h).symm.trans
          ((congrArg a he).trans (Classical.choose_spec k))
      · contradiction
    · contradiction

omit [Fintype A] [Fintype B] in
theorem graph_iff (a : D ↪ A) (b : D ↪ B) (x : A) (y : B) :
    (graph a b).run x = some y ↔ ∃ d, a d = x ∧ b d = y := by
  change (if h : x ∈ Set.range a then some (b (Classical.choose h)) else none) = _ ↔ _
  split
  · next h =>
    constructor
    · exact fun he => ⟨_,Classical.choose_spec h,Option.some.inj he⟩
    · rintro ⟨d,hd,hy⟩
      rw [a.injective ((Classical.choose_spec h).trans hd.symm),hy]
  · next hn =>
    exact ⟨fun h => by contradiction,fun ⟨d,hd,_⟩ => False.elim (hn ⟨d,hd⟩)⟩

omit [Fintype B] in
theorem graph_loss (a : D ↪ A) (b : D ↪ B) :
    (graph a b).loss + Fintype.card D = Fintype.card A := by
  have he : (graph a b).failed = univ \ univ.image a := by
    ext x
    simp only [Move.failed,mem_filter,mem_sdiff,mem_univ,true_and,mem_image]
    change (if h : x ∈ Set.range a then some (b (Classical.choose h)) else none) = none ↔ _
    split
    · next h =>
      obtain ⟨d,hd⟩ := h
      exact ⟨fun h => by contradiction,fun h => False.elim (h ⟨d,hd⟩)⟩
    · next hn =>
      exact ⟨fun _ ⟨s,hs⟩ => hn ⟨s,hs⟩,fun _ => rfl⟩
  have h := card_sdiff_add_card_eq_card (subset_univ (univ.image a))
  rw [← he,card_image_of_injective _ a.injective,card_univ,card_univ] at h
  unfold Move.loss
  exact_mod_cast h

variable {F : Type} [Field F]

theorem match_edge (f : A → B) (x : A → F) (y : B → F) :
    ∃ (down : Move ↥(supp x) ↥(supp y)) (up : Move ↥(supp y) ↥(supp x)),
      (∀ a b, down.run a = some b ↔ up.run b = some a) ∧
      (∀ a b, down.run a = some b → f a.val = b.val ∧ x a.val = y b.val) ∧
      down.loss ≤ ((collisions f x).card : ℝ) + Δ (push f x) y ∧
      up.loss ≤ ((collisions f x).card : ℝ) + Δ (push f x) y := by
  obtain ⟨e,he⟩ := partial_matching f id x y
  let a : ↥(matched f id x y) ↪ ↥(supp x) :=
    ⟨fun t => ⟨t.val,matched_subset f id x y t.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun y : ↥(supp x) => y.val) h)⟩
  let b : ↥(matched f id x y) ↪ ↥(supp y) :=
    ⟨fun t => ⟨(e t).val,matched_subset id f y x (e t).property⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun w : ↥(supp y) => w.val) h))⟩
  have hid : collisions id y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
    exact hn (mem_filter.mpr ⟨hs,fun _ _ he => he⟩)
  have hpush : push id y = y := by
    funext z
    unfold push
    rw [sum_eq_single z]
    · simp
    · intro t _ ht
      exact if_neg ht
    · simp
  refine ⟨graph a b,graph b a,?_,?_,?_,?_⟩
  · intro z w
    rw [graph_iff,graph_iff]
    constructor
    · rintro ⟨t,h,k⟩
      exact ⟨t,k,h⟩
    · rintro ⟨t,h,k⟩
      exact ⟨t,k,h⟩
  · intro z w hw
    obtain ⟨t,rfl,rfl⟩ := (graph_iff a b z w).mp hw
    exact ⟨(he t).1.symm,(he t).2.symm⟩
  · have h := matching_bound f id x y
    rw [hid,card_empty,hpush] at h
    have hh := Nat.cast_le (α:=ℝ) |>.mpr h
    have ht := graph_loss a b
    simp only [Fintype.card_coe,Nat.cast_add,Nat.cast_zero] at hh ht
    linarith only [hh,ht]
  · have h := matching_bound id f y x
    have hs : Δ y (push f x) = Δ (push f x) y := Nat.cast_injective (R:=ℝ)
      (Shortening.symm y (push f x))
    have hc := Fintype.card_congr e
    simp only [Fintype.card_coe] at hc
    rw [hid,card_empty,hpush,hs,← hc] at h
    have hh := Nat.cast_le (α:=ℝ) |>.mpr h
    have ht := graph_loss b a
    simp only [Fintype.card_coe,Nat.cast_add,Nat.cast_zero] at hh ht
    linarith only [hh,ht]

open Polynomial
variable {K : Type} [Field K] [Fintype K] {p r w m l h : ℕ}

/-- Pass the coordinate-restriction theorem to actual weighted
matches in both directions, even if nonsingleton fibers cancel. -/
theorem coordinate_edges [CharP K p] (φ : K → A → B) (f : A → ℕ → ℕ → K[X])
    (x : A → F) (y : K → B → F) {e : ℝ}
    (hr : 0 < r) (hD : r*w ≤ p) (hh : h < p) (hl : l < p)
    (hdeg : ∀ z ∈ supp x, ∀ j < r, ∀ i < m, (f z j i).natDegree < w)
    (hcount : (supp x).card * Fintype.card K < (l+1)^(h+1))
    (hbound : Jet.bound (r*w) h l < Fintype.card K)
    (hinj : ∀ z ∈ supp x, ∀ u ∈ supp x, (∀ j < r, ∀ i < m, f z j i = f u j i) → z = u)
    (hout : ∀ z ∈ supp x, ∀ u ∈ supp x, ∀ a, φ a z = φ a u → ∀ j < r,
      Jet.substAt ((X-C a)^h) m (f z j) = Jet.substAt ((X-C a)^h) m (f u j))
    (he : ∀ a, (Δ (push (φ a) x) (y a) : ℝ) ≤ e) :
    ∃ (down : ∀ a, Move ↥(supp x) ↥(supp (y a)))
      (up : ∀ a, Move ↥(supp (y a)) ↥(supp x)),
      (∀ a z u, (down a).run z = some u ↔ (up a).run u = some z) ∧
      (∀ a z u, (down a).run z = some u → φ a z.val = u.val ∧ x z.val = y a u.val) ∧
      (𝔼 a, (down a).loss) ≤ 2 * ((supp x).card * (m * (Jet.bound (r*w) h l : ℝ))) /
        Fintype.card K + e ∧
      (𝔼 a, (up a).loss) ≤ 2 * ((supp x).card * (m * (Jet.bound (r*w) h l : ℝ))) /
        Fintype.card K + e := by
  choose down up hi hv hd hu using fun a => match_edge (φ a) x (y a)
  have hjet := Jet.coordinate_collisions φ f hr hD hh hl hdeg hcount hbound hinj hout
  have hs (a : K) : collisions (φ a) x ⊆ Jet.conflict (supp x) (φ a) := by
    intro z hz
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    apply Jet.mem_conflict.mpr
    refine ⟨hm,?_⟩
    by_contra ha
    apply hn
    refine mem_filter.mpr ⟨hm,?_⟩
    intro u hu heq
    by_contra hne
    exact ha ⟨u,hu,Ne.symm hne,heq.symm⟩
  have hsum := (sum_le_sum (s:=univ) fun a _ => card_le_card (hs a)).trans hjet
  have hmean : (𝔼 a, ((collisions (φ a) x).card : ℝ)) ≤
      2 * ((supp x).card * (m * (Jet.bound (r*w) h l : ℝ))) / Fintype.card K := by
    rw [Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hsum
  refine ⟨down,up,hi,hv,?_,?_⟩
  · refine le_trans (expect_le_expect fun a _ => hd a) ?_
    rw [expect_add_distrib]
    exact add_le_add hmean (expect_le univ_nonempty fun a _ => he a)
  · refine le_trans (expect_le_expect fun a _ => hu a) ?_
    rw [expect_add_distrib]
    exact add_le_add hmean (expect_le univ_nonempty fun a _ => he a)

#print axioms match_edge
#print axioms coordinate_edges
end Transport
