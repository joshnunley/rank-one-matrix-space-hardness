import UElim

/- A linear generalized inverse. Process the rows in order. At row i every
   correction is in the kernel of the earlier rows. The same projection
   can be reused for the full scan through the candidate columns. -/
noncomputable section
namespace HardRank.Elim
open Matrix
variable {F : Type} [Field F] {n m : ℕ}

def correction (P : Sq F n) (a : Vec F n) (y : F) (v : Vec F n) (k : Fin n) :=
  v + ((y - a ⬝ᵥ v) * ((a ᵥ* P) k)⁻¹) • P.col k

def sweep (P : Sq F n) (a : Vec F n) (y : F) (v : Vec F n) : ℕ → Vec F n
  | 0 => v
  | i+1 =>
    let w := sweep P a y v i
    if h : i < n then correction P a y w ⟨i,h⟩ else w

theorem sweep_range (P : Sq F n) (a : Vec F n) (y : F) (v : Vec F n) (i : ℕ) :
    ∃ w, sweep P a y v i = v + P *ᵥ w := by
  induction i with
  | zero => exact ⟨0,by simp [sweep]⟩
  | succ i ih =>
    obtain ⟨w,hw⟩ := ih
    rw [sweep]
    split
    · rename_i hi
      let z := (y - a ⬝ᵥ sweep P a y v i) * ((a ᵥ* P) ⟨i,hi⟩)⁻¹
      refine ⟨w + z • Pi.single ⟨i,hi⟩ 1,?_⟩
      rw [correction,mulVec_add,mulVec_smul,mulVec_single_one,← add_assoc,← hw]
    · exact ⟨w,hw⟩

theorem sweep_hit (P : Sq F n) (a : Vec F n) (y : F) (v : Vec F n) (i : ℕ) :
    a ⬝ᵥ sweep P a y v i = y ∨ ∀ j : Fin n, j.val < i → (a ᵥ* P) j = 0 := by
  induction i with
  | zero => right; intro _ hj; omega
  | succ i ih =>
    rw [sweep]
    split
    · rename_i hi
      let j : Fin n := ⟨i,hi⟩
      by_cases hz : (a ᵥ* P) j = 0
      · rcases ih with ih|ih
        · left; rw [correction,ih,sub_self,zero_mul,zero_smul,add_zero,ih]
        · right; intro k hk
          by_cases e : k.val = i
          · exact (show j = k from Fin.ext e.symm) ▸ hz
          exact ih k (by omega)
      left
      rw [correction,dotProduct_add,dotProduct_smul,← vecMul_apply,smul_eq_mul,
        mul_assoc,inv_mul_cancel₀ hz,mul_one]
      abel
    · exact ih.imp_right fun h j _ => h j (by omega)

theorem sweep_solves (P : Sq F n) (a : Vec F n) (x v : Vec F n)
    (h : P *ᵥ (x-v) = x-v) : a ⬝ᵥ sweep P a (a ⬝ᵥ x) v n = a ⬝ᵥ x := by
  rcases sweep_hit P a (a ⬝ᵥ x) v n with he | hn
  · exact he
  have hz : a ᵥ* P = 0 := funext fun j => hn j j.isLt
  obtain ⟨w,hw⟩ := sweep_range P a (a ⬝ᵥ x) v n
  rw [hw,dotProduct_add,dotProduct_mulVec,hz,zero_dotProduct,add_zero]
  have h0 := congrArg (a ⬝ᵥ ·) h
  rw [dotProduct_mulVec,hz,zero_dotProduct,dotProduct_sub] at h0
  exact (sub_eq_zero.mp h0.symm).symm

def partialSolve (H : Matrix (Fin m) (Fin n) F) (y : Vec F m) : ℕ → Vec F n
  | 0 => 0
  | i+1 =>
    let v := partialSolve H y i
    if h : i < m then sweep (reduce H i) (H ⟨i,h⟩) (y ⟨i,h⟩) v n else v

theorem partial_eq (H : Matrix (Fin m) (Fin n) F) (x : Vec F n) (i : ℕ) :
    ∀ j : Fin m, j.val < i → (H *ᵥ partialSolve H (H *ᵥ x) i) j = (H *ᵥ x) j := by
  induction i with
  | zero => intro _ hj; omega
  | succ i ih =>
    intro j hj
    rw [partialSolve]
    split
    · rename_i hi
      let v := partialSolve H (H *ᵥ x) i
      have hp := reduce_spec H i
      by_cases he : j.val = i
      · subst i
        have hz : reduce H j.val *ᵥ (x-v) = x-v := by
          apply hp.fixes
          intro k hk
          rw [mulVec_sub,Pi.sub_apply,sub_eq_zero]
          exact (ih k hk).symm
        exact sweep_solves (reduce H j.val) (H j) x v hz
      obtain ⟨w,hw⟩ := sweep_range (reduce H i) (H ⟨i,hi⟩) ((H *ᵥ x) ⟨i,hi⟩) v n
      rw [hw,mulVec_add,Pi.add_apply,hp.into w j (by omega),add_zero]
      exact ih j (by omega)
    · exact ih j (by omega)

/-- Track linearity on the right hand side, so the solution procedure
    itself gives a linear map even on inconsistent systems. -/
def sweepLin (P : Sq F n) (a : Vec F n) (y : Vec F m →ₗ[F] F)
    (v : Vec F m →ₗ[F] Vec F n) : ℕ → Vec F m →ₗ[F] Vec F n
  | 0 => v
  | i+1 =>
    let w := sweepLin P a y v i
    if h : i < n then
      let j : Fin n := ⟨i,h⟩
      let l : Vec F m →ₗ[F] F := ∑ z, a z • (LinearMap.proj z).comp w
      w + ((((a ᵥ* P) j)⁻¹) • (y - l)).smulRight (P.col j)
    else w

theorem sweepLin_apply (P : Sq F n) (a : Vec F n) (y : Vec F m →ₗ[F] F)
    (v : Vec F m →ₗ[F] Vec F n) (i : ℕ) (x : Vec F m) :
    sweepLin P a y v i x = sweep P a (y x) (v x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sweepLin,sweep]
    split
    · simp only [LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
        LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
        ih,smul_eq_mul,correction,dotProduct]
      rw [mul_comm]
    · exact ih

def build (H : Matrix (Fin m) (Fin n) F) : ℕ → Vec F m →ₗ[F] Vec F n
  | 0 => 0
  | i+1 =>
    let v := build H i
    if h : i < m then sweepLin (reduce H i) (H ⟨i,h⟩) (LinearMap.proj ⟨i,h⟩) v n else v

def solve (H : Matrix (Fin m) (Fin n) F) := build H m

theorem build_apply (H : Matrix (Fin m) (Fin n) F) (y : Vec F m) (i : ℕ) :
    build H i y = partialSolve H y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [build,partialSolve]
    split
    · rw [sweepLin_apply,ih]; rfl
    · exact ih

theorem solve_eq (H : Matrix (Fin m) (Fin n) F) (x : Vec F n) :
    H *ᵥ solve H (H *ᵥ x) = H *ᵥ x := by
  rw [solve,build_apply]
  exact funext fun j => partial_eq H x m j j.isLt

end HardRank.Elim
#print axioms HardRank.Elim.solve_eq
