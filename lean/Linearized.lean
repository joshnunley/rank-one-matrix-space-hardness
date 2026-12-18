import ProjectionGap
open Polynomial Finset Module DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Penalty
variable {E F : Type} [Field E] [Field F] {n m r : ℕ}

variable (F) [Fintype F] [Algebra F E]

def powerMap (j : ℕ) : E →ₗ[F] E where
  toFun y := y^(Fintype.card F ^ j)
  map_add' := by
    intro y z
    induction j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_mul,ih,pow_mul y,pow_mul z]
      exact map_add (FiniteField.frobeniusAlgHom F E) _ _
  map_smul' := by
    intro c y
    rw [Algebra.smul_def,mul_pow,← map_pow,FiniteField.pow_card_pow]
    rw [RingHom.id_apply,Algebra.smul_def]

def lin (c : Fin n → E) : E →ₗ[F] E :=
  ∑ j, c j • powerMap F j.val

def encode : (Fin n → E) →ₗ[F] (E →ₗ[F] E) where
  toFun := lin F
  map_add' := by
    intro c d
    simp only [lin,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intro z c
    simp only [lin,Pi.smul_apply,smul_sum,RingHom.id_apply,smul_assoc]

def poly (c : Fin n → E) : E[X] :=
  ∑ j, C (c j) * X^(Fintype.card F ^ j.val)

theorem apply_lin (c : Fin n → E) (y : E) :
    encode F c y = (poly F c).eval y := by
  change lin F c y = _
  have hh : (poly F c).eval y = ∑ j, (C (c j)*X^(Fintype.card F ^ j.val)).eval y :=
    map_sum (evalRingHom y) _ _
  rw [hh,lin,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,eval_pow,eval_X]
  rfl

omit [Algebra F E] in
theorem poly_ne (c : Fin n → E) (hc : c ≠ 0) : poly F c ≠ 0 := by
  intro h
  apply hc
  funext i
  have h1 := congrArg (lcoeff E (Fintype.card F ^ i.val)) h
  rw [poly,map_sum,map_zero,sum_eq_single i] at h1
  · change c i = 0
    simpa only [lcoeff_apply,coeff_C_mul_X_pow,if_true] using h1
  · intro j _ hn
    have he : Fintype.card F ^ i.val ≠ Fintype.card F ^ j.val :=
      fun h => hn (Fin.ext ((Nat.pow_right_injective (Fintype.one_lt_card (α:=F))) h).symm)
    simp [he]
  · simp

omit [Algebra F E] in
theorem poly_degree (c : Fin n → E) :
    (poly F c).natDegree ≤ (Fintype.card F)^(n-1) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

theorem small_kernel [Fintype E] (c : Fin n → E) (hc : c ≠ 0) :
    finrank F (LinearMap.ker (encode F c)) ≤ n-1 := by
  let S := LinearMap.ker (encode F c)
  have hB : (univ.filter (fun y => y ∈ S)).card ≤ (poly F c).natDegree := by
    apply card_le_degree_of_subset_roots
    intro y hy
    apply (mem_roots (poly_ne F c hc)).mpr
    rw [IsRoot.def,← apply_lin]
    exact (mem_filter.mp hy).2
  have ht : (Fintype.card F)^finrank F S ≤ (Fintype.card F)^(n-1) := by
    rw [← Module.card_eq_pow_finrank]
    exact le_trans (Fintype.card_le_of_injective
      (fun y : S => (⟨y.val,mem_filter.mpr ⟨mem_univ _,y.property⟩⟩ :
        ↥(univ.filter fun y => y ∈ S))) (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(univ.filter fun y => y ∈ S) => z.val) h))) (by
          rw [Fintype.card_coe]
          exact hB.trans (poly_degree F c))
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp ht

end Outer.Penalty
#print axioms Outer.Penalty.apply_lin
#print axioms Outer.Penalty.small_kernel
