import JetCircuit
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Jet
variable {A B : Type*}

def conflict (S : Finset A) (φ : A → B) :=
  S.filter fun s => ∃ t ∈ S, s ≠ t ∧ φ s = φ t

theorem mem_conflict {S : Finset A} {φ : A → B} {s : A} :
    s ∈ conflict S φ ↔ s ∈ S ∧ ∃ t ∈ S, s ≠ t ∧ φ s = φ t := mem_filter

theorem conflict_sub (S : Finset A) (φ : A → B) : conflict S φ ⊆ S := filter_subset _ _

theorem fiber_count [DecidableEq B] {S : Finset A} {T : Finset B} {φ : A → B}
    (h : ∀ s ∈ S, φ s ∈ T) :
    ∑ b ∈ T, (S.filter fun s => φ s = b).card = S.card := by
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr h]

/-- Every fiber with at least two elements costs at most twice its deficit. -/
theorem twice [DecidableEq B] (S : Finset A) (φ : A → B) :
    (conflict S φ).card ≤ 2 * (S.card - (S.image φ).card) := by
  have hh : (conflict S φ).card + 2 * (S.image φ).card ≤ 2 * S.card := by
    have h1 : ∀ s ∈ conflict S φ, φ s ∈ S.image φ :=
      fun s hs => mem_image_of_mem φ (mem_conflict.mp hs).1
    have h2 : ∀ s ∈ S, φ s ∈ S.image φ := fun s hs => mem_image_of_mem φ hs
    rw [← fiber_count h1,← fiber_count h2,Finset.mul_sum,Nat.mul_comm 2,
      ← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro b hb
    obtain ⟨x,hx,he⟩ := mem_image.mp hb
    have hp : 1 ≤ (S.filter fun s => φ s = b).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    by_cases hz : ((conflict S φ).filter fun s => φ s = b).Nonempty
    · obtain ⟨s,hs⟩ := hz
      obtain ⟨ht,hb'⟩ := mem_filter.mp hs
      obtain ⟨hs',t,ht',hne,he'⟩ := mem_conflict.mp ht
      have hd : 1 < (S.filter fun s => φ s = b).card :=
        one_lt_card.mpr ⟨s,mem_filter.mpr ⟨hs',hb'⟩,t,mem_filter.mpr ⟨ht',he'.symm.trans hb'⟩,hne⟩
      have hc := card_le_card (filter_subset_filter (fun s => φ s = b)
        (conflict_sub S φ))
      omega
    · rw [not_nonempty_iff_eq_empty.mp hz,card_empty]
      omega
  omega

variable {K : Type*} [Fintype K]

def exceptions (φ : K → A → B) (S : Finset A) (f : A) :=
  univ.filter fun a => ∃ g ∈ S, f ≠ g ∧ φ a f = φ a g

theorem mem_exceptions {φ : K → A → B} {S : Finset A} {f : A} {a : K} :
    a ∈ exceptions φ S f ↔ ∃ g ∈ S, f ≠ g ∧ φ a f = φ a g := by
  simp [exceptions,mem_filter]

theorem remove_label [DecidableEq A] [DecidableEq B] {S : Finset A}
    (φ : K → A → B) (f : A) (hf : f ∈ S) (a : K) :
    S.card - (S.image (φ a)).card ≤
      ((S.erase f).card - ((S.erase f).image (φ a)).card) +
      if a ∈ exceptions φ S f then 1 else 0 := by
  have he := card_erase_add_one hf
  have hi : S.image (φ a) = insert (φ a f) ((S.erase f).image (φ a)) := by
    rw [← image_insert,insert_erase hf]
  rw [hi]
  split
  · have := card_le_card (subset_insert (φ a f) ((S.erase f).image (φ a)))
    omega
  · next hne =>
    have ht : φ a f ∉ (S.erase f).image (φ a) := by
      intro hm
      obtain ⟨g,hg,ht⟩ := mem_image.mp hm
      exact hne (mem_exceptions.mpr ⟨g,mem_of_mem_erase hg,(ne_of_mem_erase hg).symm,ht.symm⟩)
    rw [card_insert_of_notMem ht]
    omega

theorem peel [DecidableEq B] {S : Finset A} {N : ℕ} {φ : K → A → B}
    (hx : ∀ T ⊆ S, T.Nonempty → ∃ f ∈ T, (exceptions φ T f).card ≤ N) :
    ∑ a : K, (S.card - (S.image (φ a)).card) ≤ S.card * N := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨f,hf,hbad⟩ := hx S (Subset.refl _) hs
    have ih' := ih (S.erase f) (erase_ssubset hf)
      (fun T ht => hx T (ht.trans (erase_subset f S)))
    refine le_trans (sum_le_sum (fun a _ => remove_label φ f hf a)) ?_
    rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter]
    refine le_trans (Nat.add_le_add ih' hbad) ?_
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,card_erase_add_one hf]

variable [Field K] {p h D l : ℕ} {S : Finset K[X]}


/-- Hair–Sahai Lemma 3.1 in total-count form. The two inequalities on
the integer l are made explicit so no rounding convention is needed. -/
theorem deficit [CharP K p] (hD : D ≤ p) (hh : h < p) (hl : l < p)
    (hdeg : ∀ f ∈ S, f.natDegree < D)
    (hcount : S.card * Fintype.card K < (l+1)^(h+1))
    (hbound : bound D h l < Fintype.card K) :
    ∑ a : K, (S.card - (S.image (jet h a)).card) ≤ S.card * bound D h l := by
  apply peel
  intro T ht hn
  obtain ⟨f,hf,hb⟩ := sparse_label hD hh hl hn (fun g hg => hdeg g (ht hg))
    ((Nat.mul_le_mul_right _ (card_le_card ht)).trans_lt hcount) hbound
  refine ⟨f,hf,?_⟩
  have he : exceptions (jet h) T f = bad h T f := by
    ext a
    rw [mem_exceptions,bad,mem_filter]
    exact (and_iff_right (mem_univ _)).symm
  rw [he]
  exact hb

theorem collisions [CharP K p] (hD : D ≤ p) (hh : h < p) (hl : l < p)
    (hdeg : ∀ f ∈ S, f.natDegree < D)
    (hcount : S.card * Fintype.card K < (l+1)^(h+1))
    (hbound : bound D h l < Fintype.card K) :
    ∑ a : K, (conflict S (jet h a)).card ≤ 2 * (S.card * bound D h l) := by
  refine le_trans (sum_le_sum (fun a _ => twice S (jet h a))) ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (deficit hD hh hl hdeg hcount hbound)

#print axioms deficit
#print axioms collisions
end Jet
