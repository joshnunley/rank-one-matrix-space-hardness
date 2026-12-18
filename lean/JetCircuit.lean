import JetOrder
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Jet
variable {K : Type*} [Field K] {p h D l : ℕ}

def bound (D h l : ℕ) := (1+h*D)*l
def vanishes (D : ℕ) (S : Finset K[X]) (c : Box h l → K) :=
  ∀ f ∈ S, poly c (coords D h f) = 0

theorem degree_bound {f : K[X]} (hf : f.natDegree < D) (c : Box h l → K) :
    (poly c (coords D h f)).natDegree ≤ bound D h l := by
  apply natDegree_sum_le_of_forall_le
  intro b _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
  rw [natDegree_X_pow]
  calc
    _ ≤ l + ∑ _j : Fin h, l * D := by
      apply Nat.add_le_add (Nat.lt_succ_iff.mp b.1.isLt)
      refine natDegree_prod_le _ _ |>.trans (sum_le_sum ?_)
      intro j _
      rw [natDegree_pow,coords,coord_degree hf]
      exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (b.2 j).isLt)
    _ = bound D h l := by simp [bound]; ring

variable [Fintype K] {S : Finset K[X]}

theorem dependence (hdeg : ∀ f ∈ S, f.natDegree < D)
    (hcount : S.card * Fintype.card K < (l+1)^(h+1))
    (hbound : bound D h l < Fintype.card K) :
    ∃ c : Box h l → K, vanishes D S c ∧ ∃ b, c b ≠ 0 := by
  let v : Box h l → (↥S × K → K) :=
    fun b t => eval t.2 (term b (coords D h t.1.val))
  have hv : ¬LinearIndependent K v := by
    intro hlin
    have he := hlin.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at he
    apply hcount.not_ge
    simpa [Box,Fintype.card_fun,pow_succ',Fintype.card_prod] using he
  obtain ⟨c,hc,he⟩ := Fintype.not_linearIndependent_iff.mp hv
  refine ⟨c,?_,he⟩
  intro f hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α:=K))
    ?_ ((degree_bound (hdeg f hf) c).trans_lt hbound)
  intro a
  have ht := congrFun hc (⟨f,hf⟩,a)
  change evalRingHom a _ = 0
  rw [poly,map_sum]
  simpa [Finset.sum_apply, v] using ht

def active (c : Box h l → K) : Finset (Box h l) := univ.filter (fun b => c b ≠ 0)

omit [Fintype K] in
theorem varies {f : K[X]} (hf : f.natDegree < D) {c : Box h l → K}
    (he : poly c (coords D h f) = 0) {b : Box h l} (hb : c b ≠ 0) :
    ∃ i, ∃ d, c d ≠ 0 ∧ d.2 i ≠ b.2 i := by
  by_contra! ha
  have ht : ∀ d, c d ≠ 0 → d.2 = b.2 := fun d hd => funext fun i => ha i d hd
  let u := ∏ j, coords D h f j ^ (b.2 j).val
  have hu : u ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (coord_ne hf _)
  have hz : ∑ d, C (c d) * X^d.1.val = 0 := by
    apply mul_right_cancel₀ hu
    rw [zero_mul,← he,Finset.sum_mul,poly]
    apply sum_congr rfl
    intro d _
    by_cases hd : c d = 0
    · simp [hd]
    · rw [term,ht d hd,mul_assoc]
  have hr := congrArg (lcoeff K b.1.val) hz
  rw [map_sum,map_zero,sum_eq_single b] at hr
  · exact hb (by simpa [coeff_C_mul_X_pow] using hr)
  · intro d _ hn
    by_cases hd : c d = 0
    · simp [hd]
    have hne : b.1.val ≠ d.1.val :=
      fun hbd => hn (Prod.ext (Fin.ext hbd.symm) (ht d hd))
    simp [hne]
  · simp

omit [Fintype K] in
theorem mixed_zero {g : K[X]} (hg : g.natDegree < D) {c : Box h l → K}
    (he : poly c (coords D h g) = 0) (i : Fin h) (b : Box h l)
    (ht : ∀ j, i < j → ∀ d, c d ≠ 0 → d.2 j = b.2 j) (P : Fin h → K[X]) :
    poly c (mix i P (coords D h g)) = 0 := by
  let R := coords D h g
  let high (A : Fin h → K[X]) := ∏ j, if i < j then A j ^ (b.2 j).val else 1
  have hn : high R ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    split
    · exact pow_ne_zero _ (coord_ne hg _)
    · exact one_ne_zero
  apply mul_right_cancel₀ hn
  rw [zero_mul,← zero_mul (high P),← he,poly,poly,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro d _
  by_cases hd : c d = 0
  · simp [hd]
  rw [term,term,mul_assoc,mul_assoc (C _),mul_assoc,mul_assoc (X^_)]
  congr 2
  unfold high
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hj : i < j
  · simp [mix,hj,ht j hj d hd,R,mul_comm]
  · simp [mix,hj]

omit [Fintype K] in
/-- A relation with minimal support has a nonzero weighted evaluation.
Subtracting a scalar multiple of the original relation removes a monomial. -/
theorem active_weight [CharP K p] (hl : l < p)
    {c : Box h l → K} (hc : vanishes D S c)
    (hmin : ∀ d : Box h l → K, vanishes D S d → (∃ b, d b ≠ 0) →
      (active c).card ≤ (active d).card)
    (i : Fin h) {b e : Box h l} (hb : c b ≠ 0) (he : c e ≠ 0) (hne : e.2 i ≠ b.2 i) :
    ∃ f ∈ S, poly (weight i c) (coords D h f) ≠ 0 := by
  by_contra! ha
  let d := fun t => weight i c t - ((b.2 i).val:K)*c t
  have hd : vanishes D S d := by
    intro f hf
    have ht : poly d (coords D h f) = poly (weight i c) (coords D h f) -
        C ((b.2 i).val:K) * poly c (coords D h f) := by
      rw [poly,poly,poly,Finset.mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro t _
      unfold d
      rw [map_sub,map_mul,sub_mul,mul_assoc (C _)]
    rw [ht,ha f hf,hc f hf,mul_zero,sub_zero]
  have hd' : d e ≠ 0 := by
    have hh : ((e.2 i).val:K) ≠ ((b.2 i).val:K) := by
      intro hcast
      exact hne (Fin.ext (CharP.natCast_injOn_Iio K p
        ((Nat.lt_succ_iff.mp (e.2 i).isLt).trans_lt hl)
        ((Nat.lt_succ_iff.mp (b.2 i).isLt).trans_lt hl) hcast))
    unfold d weight
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hh) he
  apply (hmin d hd ⟨e,hd'⟩).not_gt
  apply card_lt_card
  constructor
  · intro t ht
    simp only [active,mem_filter,mem_univ,true_and] at ht ⊢
    intro heq
    exact ht (by simp [d,weight,heq])
  · intro hsub
    have ht := hsub (show b ∈ active c by simp [active,hb])
    exact (mem_filter.mp ht).2 (by simp [d,weight])

def bad (h : ℕ) (S : Finset K[X]) (f : K[X]) : Finset K :=
  univ.filter fun a => ∃ g ∈ S, f ≠ g ∧ jet h a f = jet h a g

/-- One label has at most (1+hD)l bad evaluation points. -/
theorem sparse_label [CharP K p] (hD : D ≤ p) (hh : h < p) (hl : l < p)
    (hs : S.Nonempty) (hdeg : ∀ f ∈ S, f.natDegree < D)
    (hcount : S.card * Fintype.card K < (l+1)^(h+1))
    (hbound : bound D h l < Fintype.card K) :
    ∃ f ∈ S, (bad h S f).card ≤ bound D h l := by
  let A : Finset (Box h l → K) := univ.filter fun c => vanishes D S c ∧ ∃ b, c b ≠ 0
  have hA : A.Nonempty := by
    obtain ⟨c,hc⟩ := dependence hdeg hcount hbound
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  obtain ⟨c,hc,hmin⟩ := exists_min_image A (fun c => (active c).card) hA
  obtain ⟨hvan,b,hb⟩ := (mem_filter.mp hc).2
  obtain ⟨u,hu⟩ := hs
  let I := univ.filter fun i => ∃ d, c d ≠ 0 ∧ d.2 i ≠ b.2 i
  have hI : I.Nonempty := by
    obtain ⟨j,hj⟩ := varies (hdeg u hu) (hvan u hu) hb
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := I.max' hI
  obtain ⟨d,hd,hdi⟩ := (mem_filter.mp (I.max'_mem hI)).2
  obtain ⟨f,hf,hn⟩ := active_weight hl hvan (fun t ht ht' =>
    hmin t (mem_filter.mpr ⟨mem_univ _,ht,ht'⟩)) i hb hd hdi
  have ht : ∀ j, i < j → ∀ t, c t ≠ 0 → t.2 j = b.2 j := by
    intro j hj t he
    by_contra hne
    exact hj.not_ge (I.le_max' j (mem_filter.mpr ⟨mem_univ _,t,he,hne⟩))
  refine ⟨f,hf, le_trans ?_ (degree_bound (hdeg f hf) (weight i c))⟩
  apply card_le_degree_of_subset_roots
  intro a ha
  obtain ⟨g,hg,hne,hj⟩ := (mem_filter.mp (show a ∈ bad h S f from ha)).2
  apply (mem_roots hn).mpr
  exact collision_root hD hh (hdeg f hf) (hdeg g hg) hne a hj i c (hvan f hf)
    (mixed_zero (hdeg g hg) (hvan g hg) i b ht _)

#print axioms sparse_label
end Jet
