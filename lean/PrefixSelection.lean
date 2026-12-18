import JetExpansion
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Jet

variable {K A B C T : Type*} [Fintype K] {N m : ℕ}
variable {S : Finset A} {φ : K → A → B} {ψ : K → C → T} {c : ℕ → A → C}

/-- Equal outputs with a common prefix force the next symbols to
coincide under the corresponding test. -/
def respects (S : Finset A) (φ : K → A → B) (ψ : K → C → T)
    (c : ℕ → A → C) (m : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ a, φ a x = φ a y →
    ∀ i < m, (∀ j < i, c j x = c j y) → ψ a (c i x) = ψ a (c i y)

/-- Select a path through the prefix tree. At each vertex only the
distinct children matter, even when the subtrees vary greatly in size. -/
theorem prefix_sparse [DecidableEq C]
    (hs : S.Nonempty) (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i < m, c i x = c i y) → x = y)
    (hnext : respects S φ ψ c m)
    (htest : ∀ i < m, ∀ U ⊆ S.image (c i), U.Nonempty →
      ∃ t ∈ U, (exceptions ψ U t).card ≤ N) :
    ∃ x ∈ S, (exceptions φ S x).card ≤ m * N := by
  induction m generalizing S c with
  | zero =>
    obtain ⟨x,hx⟩ := hs
    refine ⟨x,hx,?_⟩
    have he : exceptions φ S x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨y,hy,hne,_⟩ := mem_exceptions.mp ha
      exact hne (hinj x hx y hy (by simp))
    simp [he]
  | succ m ih =>
    obtain ⟨t,ht,hb⟩ := htest 0 (by omega) _ (Subset.refl _) (hs.image _)
    let U := S.filter (fun x => c 0 x = t)
    have hu : U.Nonempty := by
      obtain ⟨z,hz,he⟩ := mem_image.mp ht
      exact ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
    have hsub : U ⊆ S := filter_subset _ _
    have hzero : ∀ x ∈ U, ∀ y ∈ U, c 0 x = c 0 y :=
      fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have step : ∀ x ∈ U, ∀ y ∈ U, ∀ i, (∀ j < i, c (j+1) x = c (j+1) y) →
        ∀ j < i+1, c j x = c j y := by
      intro x hx y hy i h j hj
      cases j with
      | zero => exact hzero x hx y hy
      | succ j => exact h j (by omega)
    have hstep : respects U φ ψ (fun j => c (j+1)) m :=
      fun x hx y hy a he i hi h => hnext x (hsub hx) y (hsub hy) a he (i+1)
        (by omega) (step x hx y hy i h)
    obtain ⟨x,hx,hl⟩ := ih (c:=fun j => c (j+1)) hu
      (fun x hx y hy h => hinj x (hsub hx) y (hsub hy) (step x hx y hy m h))
      hstep (fun j hj V hv => htest (j+1) (by omega) V (hv.trans (image_mono _ hsub)))
    refine ⟨x,hsub hx,?_⟩
    have hinc : exceptions φ S x ⊆ exceptions φ U x ∪ exceptions ψ (S.image (c 0)) t := by
      intro a ha
      obtain ⟨y,hy,hne,he⟩ := mem_exceptions.mp ha
      by_cases hy' : c 0 y = t
      · exact mem_union.mpr (Or.inl (mem_exceptions.mpr ⟨y,mem_filter.mpr ⟨hy,hy'⟩,hne,he⟩))
      have h0 := hnext x (hsub hx) y hy a he 0 (by omega) (by simp)
      rw [(mem_filter.mp hx).2] at h0
      exact mem_union.mpr (Or.inr (mem_exceptions.mpr
        ⟨c 0 y,mem_image_of_mem _ hy,Ne.symm hy',h0⟩))
    rw [Nat.succ_mul]
    exact (card_le_card hinc).trans ((card_union_le _ _).trans (Nat.add_le_add hl hb))

theorem prefix_deficit [DecidableEq B] [DecidableEq C]
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i < m, c i x = c i y) → x = y)
    (hnext : respects S φ ψ c m)
    (htest : ∀ i < m, ∀ U ⊆ S.image (c i), U.Nonempty →
      ∃ t ∈ U, (exceptions ψ U t).card ≤ N) :
    ∑ a : K, (S.card - (S.image (φ a)).card) ≤ S.card * (m * N) := by
  apply peel
  intro V hv hs
  exact prefix_sparse (c:=c) (ψ:=ψ) hs
    (fun x hx y hy => hinj x (hv hx) y (hv hy))
    (fun x hx y hy => hnext x (hv hx) y (hv hy))
    (fun i hi U hu => htest i hi U (hu.trans (image_mono _ hv)))

variable [Field K] {p h D l : ℕ}

/-- Coordinate collision estimate for any packing that has the stated
degree and first-difference properties. -/
theorem prefix_collisions [CharP K p] {c : ℕ → A → K[X]}
    (hD : D ≤ p) (hh : h < p) (hl : l < p)
    (hdeg : ∀ i < m, ∀ x ∈ S, (c i x).natDegree < D)
    (hcount : S.card * Fintype.card K < (l+1)^(h+1))
    (hbound : bound D h l < Fintype.card K)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i < m, c i x = c i y) → x = y)
    (hnext : respects S φ (jet h) c m) :
    ∑ a : K, (conflict S (φ a)).card ≤ 2 * (S.card * (m * bound D h l)) := by
  refine le_trans (sum_le_sum (fun a _ => twice S (φ a))) ?_
  rw [← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  apply prefix_deficit hinj hnext
  intro i hi U hu hs
  have hd : ∀ f ∈ U, f.natDegree < D := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hu hf)
    exact hdeg i hi x hx
  obtain ⟨f,hf,hb⟩ := sparse_label hD hh hl hs hd
    ((Nat.mul_le_mul_right _ ((card_le_card hu).trans card_image_le)).trans_lt hcount) hbound
  refine ⟨f,hf,?_⟩
  have he : exceptions (jet h) U f = bad h U f := by
    ext a
    rw [mem_exceptions,bad,mem_filter]
    exact (and_iff_right (mem_univ _)).symm
  rw [he]
  exact hb

#print axioms prefix_sparse
#print axioms prefix_collisions
end Jet
