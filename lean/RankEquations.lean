import DistanceRank
open Matrix Module
noncomputable section
namespace DistanceRank

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n r b D : ℕ}

/-- Rows of the explicit parity-check matrix over the base field. -/
abbrev Tests (n r b D : ℕ) := (Fin n × Fin r) ⊕ (Fin n × Fin b × Fin D)

/-- An input check matrix H has r rows. Each output equation is
supported on one row or one column of the unknown n by n matrix. -/
def equations (H : Matrix (Fin r) (Fin n) F) (α : Basis (Fin D) F E)
    (γ : E) (b : ℕ) : Matrix (Tests n r b D) (Fin n × Fin n) F :=
  Matrix.of fun t ij =>
    match t with
    | .inl (i,k) => if i = ij.1 then H k ij.2 else 0
    | .inr (j,a,d) => if j = ij.2 then
        α.equivFun ((γ ^ (b*j.val+a.val)) ^ ij.1.val) d else 0

def flat (M : Square F n) (ij : Fin n × Fin n) := M ij.1 ij.2

theorem row_equation (H : Matrix (Fin r) (Fin n) F) (α : Basis (Fin D) F E)
    (γ : E) (M : Square F n) (i : Fin n) (k : Fin r) :
    ((equations H α γ b) *ᵥ flat M) (.inl (i,k)) = (H *ᵥ M.row i) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, equations, of_apply, flat]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem column_equation (H : Matrix (Fin r) (Fin n) F) (α : Basis (Fin D) F E)
    (γ : E) (M : Square F n) (j : Fin n) (a : Fin b) (d : Fin D) :
    ((equations H α γ b) *ᵥ flat M) (.inr (j,a,d)) =
      α.equivFun (atPoint (γ^(b*j.val+a.val)) (M.col j)) d := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, equations, of_apply, flat,
    atPoint, ← Algebra.smul_def, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, map_smul, Pi.smul_apply, smul_eq_mul, col_apply, mul_comm]
  · intro l _ h
    simp [Ne.symm h]
  · simp

theorem equations_iff (H : Matrix (Fin r) (Fin n) F) (α : Basis (Fin D) F E)
    (γ : E) (M : Square F n) :
    equations H α γ b *ᵥ flat M = 0 ↔ M ∈ space (LinearMap.ker H.mulVecLin) γ b := by
  constructor
  · intro he
    constructor
    · intro i
      rw [LinearMap.mem_ker, mulVecLin_apply]
      funext k
      rw [← row_equation (b := b) H α γ, he]
      rfl
    · intro j a ha
      apply α.equivFun.injective
      rw [map_zero]
      funext d
      exact (column_equation H α γ M j (⟨a,ha⟩ : Fin b) d).symm.trans
        (congrFun he _)
  · intro hm
    funext t
    rcases t with ⟨i,k⟩ | ⟨j,a,d⟩
    · rw [row_equation]
      exact congrFun (LinearMap.mem_ker.mp (hm.1 i)) k
    · rw [column_equation, hm.2 j a.val a.isLt, map_zero]
      rfl

theorem equation_count (hT : 0 < T) (hb : b = (n-1)/(D*T)) (r : ℕ) :
    Fintype.card (Tests n r b D) ≤ n*r + n*(n-1) := by
  have hd : D ≤ D*T := by nlinarith
  have hb' : b * D ≤ n-1 := by
    rw [hb]
    exact (Nat.mul_le_mul_left _ hd).trans (Nat.div_mul_le_self _ _)
  simp only [Tests, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left n hb') _

theorem field_size_bound {q : ℕ} (hq : 1 < q) (hn : 0 < n)
    (hD : D = Nat.clog q (n*n+1)) : q^D < (n*n+1)*q := by
  have hd : 0 < D := hD.symm ▸ Nat.clog_pos hq (by nlinarith)
  have he : q^(D-1) < n*n+1 :=
    (Nat.lt_clog_iff_pow_lt hq).mp (by rw [← hD]; omega)
  have h := Nat.mul_lt_mul_of_pos_right he (show 0 < q by omega)
  rw [← pow_succ, Nat.sub_add_cancel hd] at h
  exact h

end DistanceRank

#print axioms DistanceRank.equations_iff
#print axioms DistanceRank.equation_count
#print axioms DistanceRank.field_size_bound
