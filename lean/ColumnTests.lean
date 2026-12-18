import DistanceRank

/- The support question before intersecting with a row code. The support
   can be prescribed exactly, even when the kernels have unequal dimension. -/
namespace DistanceRank
open Matrix Module
open scoped Classical

variable {F : Type*} [Field F] {m n r : ℕ}

/-- A set of nonzero columns is attainable in rank at most r if and only if
some subspace of dimension at most r meets every listed column constraint
nontrivially. Columns outside S may all be set to zero. -/
theorem support_iff (K : Fin n → Submodule F (Word F m)) (S : Finset (Fin n)) :
    (∃ M : Matrix (Fin m) (Fin n) F, M.rank ≤ r ∧
      (∀ i, M.col i ∈ K i) ∧ (∀ i, M.col i ≠ 0 ↔ i ∈ S)) ↔
    ∃ U : Submodule F (Word F m), finrank F U ≤ r ∧ ∀ i ∈ S, U ⊓ K i ≠ ⊥ := by
  constructor
  · rintro ⟨M,hr,hK,hS⟩
    rw [rank_eq_finrank_span_cols] at hr
    refine ⟨_,hr,fun i hi => (Submodule.ne_bot_iff _).mpr ?_⟩
    exact ⟨M.col i,⟨Submodule.subset_span ⟨i,rfl⟩,hK i⟩,(hS i).mpr hi⟩
  · rintro ⟨U,hr,h⟩
    have col (i : Fin n) : ∃ w : Word F m, w ∈ U ∧ w ∈ K i ∧ (w ≠ 0 ↔ i ∈ S) := by
      by_cases hi : i ∈ S
      · obtain ⟨w,⟨hU,hK⟩,hw⟩ := (U ⊓ K i).ne_bot_iff.mp (h i hi)
        exact ⟨w,hU,hK,iff_of_true hw hi⟩
      · exact ⟨0,U.zero_mem,(K i).zero_mem,iff_of_false (not_not.mpr rfl) hi⟩
    choose w hU hK hS using col
    let M : Matrix (Fin m) (Fin n) F := Matrix.of fun j i => w i j
    refine ⟨M,?_,hK,hS⟩
    rw [rank_eq_finrank_span_cols]
    apply le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) hr
    rintro _ ⟨i,rfl⟩
    exact hU i

variable {E : Type*} [Field E] [Algebra F E] {b D T : ℕ}

/-- The folded evaluation kernels form a weak subspace design. There is
no row code here. Every U meets at most 2 D T dim(U) kernels nontrivially. -/
theorem folded_design {γ : E} (hγ : γ ≠ 0)
    (ho : ∀ i < max (b*n) n, ∀ j < max (b*n) n, γ^i = γ^j → i = j)
    (hn : 0 < n) (hb : n ≤ (b+1)*(D*T))
    (U : Submodule F (Word F n)) (S : Finset (Fin n))
    (hit : ∀ i ∈ S, U ⊓ LinearMap.ker (blockTest (F:=F) γ b i) ≠ ⊥) :
    S.card ≤ 2*D*T*finrank F U := by
  obtain ⟨M,hr,hz,hs⟩ := (support_iff _ S).mpr ⟨U,le_rfl,hit⟩
  have eq : S = Finset.univ.filter (fun i => M.col i ≠ 0) := by
    ext i
    simp [hs i]
  rw [eq]
  by_cases h : M = 0
  · have hz0 (i : Fin n) : M.col i = 0 := h ▸ rfl
    simp [hz0]
  exact (column_support hγ ho hn hb h
    (fun i a ha => congrFun (LinearMap.mem_ker.mp (hz i)) ⟨a,ha⟩)).trans
    (Nat.mul_le_mul_left _ hr)

end DistanceRank
#print axioms DistanceRank.support_iff
#print axioms DistanceRank.folded_design
