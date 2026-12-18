import ConcreteSlices
open AxisFit Transport Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {T R : Type} [Field T] [CommRing R] {n B h : ℕ}

def slice (f : Poly T n) (i : Fin n) (r : ℕ) : Poly T n :=
  ∑ a ∈ f.support, if a i = r then monomial (a.erase i) (coeff a f) else 0

theorem slice_degree (f : Poly T n) (i : Fin n) (r : ℕ) :
    (slice f i r).totalDegree ≤ f.totalDegree := by
  apply totalDegree_finsetSum_le
  intro a ha
  split
  · apply (totalDegree_monomial_le _ _).trans
    apply le_trans _ (le_totalDegree ha)
    rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp)]
    apply sum_le_sum
    intro j _
    simp only [id,Finsupp.erase_apply]
    split <;> omega
  · simp

theorem mono_slice (a : Fin n →₀ ℕ) (t : T) (i : Fin n) (φ : T →+* R)
    (x : Fin n → R) (z : R) :
    eval₂Hom φ x (monomial (a.erase i) t) * z^(a i) =
      eval₂Hom φ (Function.update x i z) (monomial a t) := by
  have hh : a.erase i + Finsupp.single i (a i) = a := by
    ext j
    by_cases he : j = i
    · subst j; simp
    · simp [he]
  have he : eval₂Hom φ x (monomial (a.erase i) t) =
      eval₂Hom φ (Function.update x i z) (monomial (a.erase i) t) := by
    rw [eval₂Hom_monomial,eval₂Hom_monomial]
    congr 1
    apply Finsupp.prod_congr
    intro j hj
    rw [Finsupp.support_erase] at hj
    have hn : j ≠ i := (mem_erase.mp hj).1
    rw [Function.update_of_ne hn]
  have ht : monomial a t = monomial (a.erase i) t * X i ^ (a i) := by
    rw [← monomial_add_single,hh]
  rw [ht,map_mul,map_pow,eval₂Hom_X',Function.update_self,he]

theorem slice_eval (f : Poly T n) (hf : f.totalDegree ≤ B) (i : Fin n) (φ : T →+* R)
    (x : Fin n → R) (z : R) :
    series (fun r : Fin (B+1) => eval₂Hom φ x (slice f i r)) z =
      eval₂Hom φ (Function.update x i z) f := by
  have he := congrArg (eval₂Hom φ (Function.update x i z)) (as_sum f)
  rw [map_sum] at he
  apply Eq.trans _ he.symm
  simp only [series,slice,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have hl : a i ≤ B := by
    refine le_trans ?_ ((degreeOf_le_totalDegree f i).trans hf)
    rw [degreeOf_eq_sup]
    exact le_sup (f:=fun m => m i) ha
  let r : Fin (B+1) := ⟨a i,by omega⟩
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · rw [if_pos (show a i = r.val from rfl)]
    exact mono_slice _ _ _ _ _ _
  intro k _ hn
  rw [if_neg (fun h => hn (Fin.ext h.symm)),map_zero,zero_mul]

theorem grid_set (h : ℕ) (x : Cube T n) (i : Fin n) (a : T) :
    gridPoint h (setCoord n i a x) = Function.update (gridPoint h x) i (node h a) := by
  funext j
  by_cases he : j = i
  · subst j
    rw [Function.update_self,gridPoint,coord_set i.isLt]
  rw [Function.update_of_ne he,gridPoint,coord_other (show j.val ≠ i.val from
    fun ht => he (Fin.ext ht))]
  rfl

theorem slice_at (h : ℕ) (x : Cube T n) (i : Fin n) (a : T) (f : Poly T n)
    (hf : f.totalDegree ≤ B) :
    series (fun r : Fin (B+1) => specialize h x (slice f i r)) (node h a) =
      specialize h (setCoord n i a x) f := by
  simp only [specialize,grid_set]
  exact slice_eval f hf _ _ _ _

end Outer
#print axioms Outer.slice_degree
#print axioms Outer.slice_at
