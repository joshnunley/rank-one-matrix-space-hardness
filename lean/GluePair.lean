import WeightedTables

/-!
Reconstructing one weighted table from two compatible tables.
The restrictions may have different label sets at different indices.
-/
noncomputable section
open scoped Classical
open Finset WeightedTables

namespace Reconstruction

/-- The extension and overlap properties needed for the local argument.
The codomain B can encode all restrictions by extending them by zero
off their domains. The labels themselves need not be vector spaces. -/
structure Cover (I V : Type*) (A : I → Type*) (B : Type*) where
  see : ∀ i, V → A i
  pair : ∀ i _j : I, A i → B
  triple : ∀ k _i _j : I, A k → B
  consistent : ∀ i j z, pair i j (see i z) = pair j i (see j z)
  join : ∀ i j, i ≠ j → ∀ x y, pair i j x = pair j i y →
    ∃ z, see i z = x ∧ see j z = y
  agree : ∀ k i j, i ≠ j → k ≠ i → k ≠ j → ∀ z x y,
    pair k i x = pair i k (see i z) → pair k j y = pair j k (see j z) →
    triple k i j x = triple k i j y ∧ (x = y → see k z = x)

variable {F I V B : Type*} {A : I → Type*} [Field F]

section Match

variable {S T D : Type*} [Fintype S] [Fintype T] [Fintype D]

omit [Fintype D] in
theorem matched_subset (f : S → B) (g : T → B) (x : S → F) (y : T → F) :
    matched f g x y ⊆ supp x :=
  fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).1

/-- Track an injection of source labels through a comparison.
The discarded domain is bounded by the unmatched count in S. -/
theorem follow [Nonempty T] (f : S → B) (g : T → B)
    (x : S → F) (y : T → F) (a : D → S)
    (ha : Function.Injective a) (hs : ∀ d, a d ∈ supp x) :
    ∃ (bad : Finset D) (q : D → T),
      bad.card ≤ (supp x).card - (matched f g x y).card ∧
      (∀ d, d ∉ bad → q d ∈ supp y ∧ g (q d) = f (a d) ∧ y (q d) = x (a d)) ∧
      ∀ d d', d ∉ bad → d' ∉ bad → q d = q d' → d = d' := by
  let bad := univ.filter (fun d => a d ∉ matched f g x y)
  have h (d : D) : ∃ t : T, d ∉ bad →
      t ∈ supp y ∧ g t = f (a d) ∧ y t = x (a d) := by
    by_cases hb : d ∈ bad
    · exact ⟨Classical.arbitrary T, fun he => (he hb).elim⟩
    have hm : a d ∈ matched f g x y := by simpa [bad] using hb
    obtain ⟨_, t, ht, he, hw⟩ := mem_filter.mp hm
    exact ⟨t, fun _ => ⟨(mem_filter.mp ht).1,he,hw⟩⟩
  choose q hq using h
  refine ⟨bad,q,?_,hq,?_⟩
  · rw [← card_sdiff_of_subset (matched_subset f g x y)]
    exact card_le_card_of_injOn a
      (fun d hd => mem_sdiff.mpr ⟨hs d,(mem_filter.mp hd).2⟩) ha.injOn
  · intro d d' hd hd' he
    have hm : a d ∈ matched f g x y := by simpa [bad] using hd
    have hm' : a d' ∈ matched f g x y := by simpa [bad] using hd'
    apply ha
    apply single_inj f x (mem_filter.mp hm).1 (mem_filter.mp hm').1
    rw [← (hq d hd).2.1, ← (hq d' hd').2.1, he]

end Match

variable [∀ i, Fintype (A i)]
variable (R : Cover I V A B) (H : ∀ i, A i → F)

def lost (i j : I) :=
  (supp (H i)).card - (matched (R.pair i j) (R.pair j i) (H i) (H j)).card

/-- A configuration involving a repeated index does not need
a triple-intersection collision charge. -/
def tripleLoss (i j k : I) :=
  if i ≠ j ∧ k ≠ i ∧ k ≠ j then
    (collisions (R.triple k i j) (H k)).card else 0

theorem embed [Fintype V] {D : Type*} [Fintype D] (p : D → V) (z : D → F) (i : I)
    (hi : Function.Injective (R.see i ∘ p))
    (hw : ∀ d, z d = H i (R.see i (p d))) :
    Δ (push (R.see i) (push p z)) (H i) + (supp z).card ≤ (supp (H i)).card := by
  rw [push_comp]
  have he := cancellation (R.see i ∘ p) z (H i) (supp z) (Subset.refl _)
    hi.injOn (fun d _ => hw d)
  omega

variable [∀ i, Nonempty (A i)]

/-- Propagate matched labels to a third table, counting every failure. -/
theorem third [Fintype V] {D : Type*} [Fintype D] (p : D → V) (z : D → F)
    (hz : ∀ d, z d ≠ 0) (i j k : I) (hij : i ≠ j)
    (hi : Function.Injective (R.see i ∘ p)) (hj : Function.Injective (R.see j ∘ p))
    (wi : ∀ d, z d = H i (R.see i (p d))) (wj : ∀ d, z d = H j (R.see j (p d))) :
    Δ (push (R.see k) (push p z)) (H k) + (supp z).card ≤
      (supp (H k)).card + 2 * (lost R H i k + lost R H j k + tripleLoss R H i j k) := by
  by_cases hki : k = i
  · subst k
    exact (embed R H p z i hi wi).trans (Nat.le_add_right _ _)
  by_cases hkj : k = j
  · subst k
    exact (embed R H p z j hj wj).trans (Nat.le_add_right _ _)
  obtain ⟨bad₁,x,h₁,hx,ix⟩ := follow (R.pair i k) (R.pair k i) (H i) (H k)
    (R.see i ∘ p) hi (fun d => mem_supp.mpr ((wi d) ▸ hz d))
  obtain ⟨bad₂,y,h₂,hy,_⟩ := follow (R.pair j k) (R.pair k j) (H j) (H k)
    (R.see j ∘ p) hj (fun d => mem_supp.mpr ((wj d) ▸ hz d))
  let bad₃ := univ.filter (fun d => d ∉ bad₁ ∧ x d ∈ collisions (R.triple k i j) (H k))
  have h₃ : bad₃.card ≤ tripleLoss R H i j k := by
    rw [tripleLoss, if_pos ⟨hij,hki,hkj⟩]
    apply card_le_card_of_injOn x
    · exact fun _ ha => (mem_filter.mp ha).2.2
    · exact fun _ ha _ hb => ix _ _ (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  let S := supp z \ (bad₁ ∪ bad₂ ∪ bad₃)
  have hg (d : D) (hd : d ∈ S) :
      d ∉ bad₁ ∧ (R.see k ∘ p) d = x d ∧ z d = H k (x d) := by
    have he := (mem_sdiff.mp hd).2
    simp only [mem_union, not_or] at he
    obtain ⟨hs,hf,hw⟩ := hx d he.1.1
    obtain ⟨hs',hf',_⟩ := hy d he.1.2
    have hsingle : x d ∈ single (R.triple k i j) (H k) := by
      by_contra hh
      exact he.2 (mem_filter.mpr ⟨mem_univ _,he.1.1,mem_sdiff.mpr ⟨hs,hh⟩⟩)
    obtain ⟨ht,hz'⟩ := R.agree k i j hij hki hkj (p d) (x d) (y d) hf hf'
    have heq := (mem_filter.mp hsingle).2 (y d) hs' ht.symm
    exact ⟨he.1.1, hz' heq.symm, (wi d).trans hw.symm⟩
  rw [push_comp]
  apply third_comparison _ _ _ S sdiff_subset
  · intro d hd e he heq
    exact ix d e (hg d hd).1 (hg e he).1
      ((hg d hd).2.1.symm.trans (heq.trans (hg e he).2.1))
  · intro d hd
    rw [(hg d hd).2.1]
    exact (hg d hd).2.2
  · have hb : (bad₁ ∪ bad₂ ∪ bad₃).card ≤
        lost R H i k + lost R H j k + tripleLoss R H i j k :=
      (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) h₃)
    have hc : supp z ⊆ S ∪ (bad₁ ∪ bad₂ ∪ bad₃) := by
      intro a ha
      by_cases h : a ∈ bad₁ ∪ bad₂ ∪ bad₃
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha,h⟩))
    exact (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))

variable [Fintype V]

/-- Glue each matched pair to a full label and push its coefficient
there. A single choice of P works for all possible third indices. -/
theorem glue_pair (i j : I) (hij : i ≠ j) :
    ∃ P : V → F, (supp P).card ≤ (supp (H i)).card ∧ ∀ k,
      Δ (push (R.see k) P) (H k) + (supp (H i)).card ≤
        (supp (H k)).card + lost R H i j +
        2 * (lost R H i k + lost R H j k + tripleLoss R H i j k) := by
  let S := matched (R.pair i j) (R.pair j i) (H i) (H j)
  have hs : S ⊆ supp (H i) := matched_subset _ _ _ _
  obtain ⟨e, he⟩ := partial_matching (R.pair i j) (R.pair j i) (H i) (H j)
  have hp (a : ↥S) : ∃ p : V, R.see i p = a ∧ R.see j p = (e a).val :=
    R.join i j hij a (e a).val (he a).1.symm
  choose p hp' using hp
  let z : ↥S → F := fun d => H i d.val
  have hz (d : ↥S) : z d ≠ 0 := (mem_supp (x := H i) (a := d.val)).mp (hs d.property)
  have ht : (supp z).card = S.card := by
    have h : supp z = univ := by ext d; simp [hz d]
    rw [h, card_univ, Fintype.card_coe]
  have hi : Function.Injective (R.see i ∘ p) := by
    intro a b hab
    exact Subtype.ext ((hp' a).1.symm.trans (hab.trans (hp' b).1))
  have hj : Function.Injective (R.see j ∘ p) := by
    intro a b hab
    exact e.injective (Subtype.ext ((hp' a).2.symm.trans (hab.trans (hp' b).2)))
  have wi (d : ↥S) : z d = H i (R.see i (p d)) := by rw [(hp' d).1]
  have wj (d : ↥S) : z d = H j (R.see j (p d)) := by
    rw [(hp' d).2]
    exact (he d).2.symm
  refine ⟨push p z, (contraction _ _).trans (ht.le.trans (card_le_card hs)), fun k => ?_⟩
  have h := third R H p z hz i j k hij hi hj wi wj
  have hl : lost R H i j = (supp (H i)).card - S.card := rfl
  omega

end Reconstruction

#print axioms Reconstruction.glue_pair
