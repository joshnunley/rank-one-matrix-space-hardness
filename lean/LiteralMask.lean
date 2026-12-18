import PathRank
open Finset Matrix AxisFit DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Routing
variable {T F I : Type} [Field T] [Field F] {l n m : ℕ}

/-- Each column is always available or chosen by one signed input bit. -/
inductive Flag (I : Type) where
  | always
  | read (i j k : I) (s t u b : Bool)

def Flag.live (C : ClauseSet I) : Flag I → Prop
  | .always => True
  | .read i j k s t u b => b = decide (C i j k s t u)

variable (R : Fin n → Test T I) (σ : Fin l ≃ (Fin 3 → I))
    (e : Fin m ≃ Address T l n)

def flag (k : Fin m) : Flag I :=
  let r := R (e k).1
  match (e k).2 with
  | none => .always
  | some (j,_,b) => .read (σ j 0) (σ j 1) (σ j 2) r.s r.t r.u b

def weights (i : Fin n) (j : Fin l) := (R i).weight (σ j)
def bits (C : ClauseSet I) (i : Fin n) (j : Fin l) :=
  decide (uses C (R i).s (R i).t (R i).u (σ j))

omit [Field T] in
theorem flag_live (C : ClauseSet I) (k : Fin m) :
    Flag.live C (flag R σ e k) ↔ active (bits R σ C (e k).1) (e k).2 := by
  unfold flag
  dsimp only
  cases (e k).2 with
  | none => exact Iff.rfl
  | some p => rcases p with ⟨j,a,b⟩; exact Iff.rfl

theorem valid_sum [Fintype I] (C : ClauseSet I) (i : Fin n) :
    (R i).pass C ↔ total (weights R σ i) (bits R σ C i) (Fin.last l) = (R i).target := by
  rw [Test.pass,finish,sum_filter,← Equiv.sum_comp σ]
  simp only [weights,bits,decide_eq_true_eq]

def wide (L : Submodule F (Square F n)) : Submodule F (Square F m) where
  carrier := {Z | Z.submatrix e.symm e.symm ∈ ambient L (weights R σ) (fun i => (R i).target)}
  zero_mem' := (ambient L (weights R σ) (fun i => (R i).target)).zero_mem
  add_mem' := fun h1 h2 => (ambient L (weights R σ) (fun i => (R i).target)).add_mem h1 h2
  smul_mem' := fun c _ h => (ambient L (weights R σ) (fun i => (R i).target)).smul_mem c h

theorem wide_iff (C : ClauseSet I) (L : Submodule F (Square F n)) (Z : Square F m) :
    Z ∈ columns (wide R σ e L) (fun k => Flag.live C (flag R σ e k)) ↔
    Admit (weights R σ) (bits R σ C) L (fun i => (R i).target) (Z.submatrix e.symm e.symm) := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro v hv i
    apply g (e.symm v)
    simpa only [flag_live,e.apply_symm_apply] using hv
  rintro ⟨h,g⟩
  refine ⟨h,?_⟩
  intro k hk i
  have h0 := g (e k) (mt (flag_live R σ e C k).mpr hk) (e i)
  simpa only [Matrix.submatrix_apply,e.symm_apply_apply] using h0

variable [Fintype I] [Fintype T]

theorem literal_gap {ε δ : ℝ} (C : ClauseSet I) (P : Prop) (L : Submodule F (Square F n))
    (h : Separates (columns L (fun i => (R i).pass C)) δ P)
    (hm : (m:ℝ)^(1-ε) ≤ (n:ℝ)^(1-δ)) :
    Separates (columns (wide R σ e L) (fun k => Flag.live C (flag R σ e k))) ε P := by
  have he : (fun i => (R i).pass C) = (fun i =>
      total (weights R σ i) (bits R σ C i) (Fin.last l) = (R i).target) :=
    funext fun i => propext (valid_sum R σ C i)
  rw [he] at h
  let W := weights R σ
  let x := bits R σ C
  constructor
  · intro hp
    obtain ⟨M,hM,hr⟩ := h.1 hp
    refine ⟨(extend W x M).submatrix e e,?_,?_⟩
    · rw [wide_iff,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
      exact construct _ _ hM
    rw [Matrix.rank_submatrix,rank_exact,hr]
  intro hp Z hz hn
  obtain ⟨h1,h2⟩ := restrict_back W x ((wide_iff R σ e C L Z).mp hz)
  have hn' : core (Z.submatrix e.symm e.symm) ≠ 0 := by
    intro he
    rw [he,extend_zero] at h2
    have h3 := congrArg (fun M => M.submatrix e e) h2
    simp only [Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id] at h3
    exact hn h3
  have hr := congrArg Matrix.rank h2
  rw [Matrix.rank_submatrix,rank_exact] at hr
  exact hm.trans_lt (hr.symm ▸ h.2 hp _ h1 hn')

end Outer.Routing
#print axioms Outer.Routing.wide_iff
#print axioms Outer.Routing.literal_gap
