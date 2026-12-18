import UOrbit
noncomputable section
namespace HardRank.Orbit
open Module Polynomial DistanceRank Matrix
variable {F : Type} [Field F] {D n r : ℕ} {c : Vec F D}

/-- Soundness of the finite test. A factor is used only in the proof.
    Reading an orbit needs no factorization. -/
theorem Full.represents [Finite F] (hd : 0 < D) (h : Full c) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
      (α : Basis (Fin D) F E) (γ : E), finrank F E = D ∧ γ ≠ 0 ∧
        (∀ i, α.equivFun (γ ^ i) = orbit c i) ∧
        ∀ i < Nat.card F ^ D - 1, ∀ j < Nat.card F ^ D - 1, γ ^ i = γ ^ j → i = j := by
  have hdeg := poly_degree c hd
  have hn : poly c ≠ 0 := by intro hc; rw [hc,natDegree_zero] at hdeg; omega
  obtain ⟨g,hg,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos _ (hdeg.symm ▸ hd : 0 < (poly c).natDegree)) hn
  let : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let γ : K := AdjoinRoot.root g
  have hroot : aeval γ (poly c) = 0 := by
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr hdiv
  have hc : eval F D γ c = γ^D := by
    rw [eval_eq]
    simp only [poly,map_sub,map_pow,aeval_X,map_sum,map_mul,aeval_C,sub_eq_zero] at hroot
    simpa only [Algebra.smul_def] using hroot.symm
  have ev := eval_orbit γ hd hc
  have hp : 1 < Nat.card F ^ D := Nat.one_lt_pow hd.ne' Finite.one_lt_card
  have hγ : γ ≠ 0 := by
    have hpow : γ ^ (Nat.card F ^ D - 1) = 1 := by
      rw [← ev,h.2,eval_unit F γ hd,pow_zero]
    intro he
    rw [he,zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have hi : Function.Injective (eval F D γ) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨i,rfl⟩ := onto h.1 v
    unfold table at *
    split at hv
    · rw [ev] at hv; exact (pow_ne_zero _ hγ hv).elim
    · rename_i hn; exact if_neg hn
  let : FiniteDimensional F K := Module.Finite.of_basis (AdjoinRoot.powerBasis hg.ne_zero).basis
  have hdv : finrank F (Vec F D) = D := by simp [Vec]
  have hk : finrank F K = D := by
    apply le_antisymm
    · rw [← hdeg]
      exact (AdjoinRoot.powerBasis hg.ne_zero).finrank.trans_le
        ((AdjoinRoot.powerBasis_dim hg.ne_zero).trans_le (natDegree_le_of_dvd hdiv hn))
    · exact hdv.symm.trans_le (LinearMap.finrank_le_finrank_of_injective hi)
  let e : Vec F D ≃ₗ[F] K := LinearEquiv.ofInjectiveOfFinrankEq (eval F D γ) hi (hdv.trans hk.symm)
  refine ⟨K,inferInstance,inferInstance,inferInstance,Basis.ofEquivFun e.symm,γ,hk,hγ,?_,?_⟩
  · intro i
    rw [Basis.equivFun_ofEquivFun,← ev i]
    exact e.symm_apply_apply _
  intro i hi' j hj' he
  have hor : orbit c i = orbit c j := hi (by rw [ev,ev,he])
  have hx := h.1 (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) (by
    simpa only [table,hi',hj',↓reduceIte] using hor)
  exact congrArg Fin.val hx

/-- Entries of the parity checks computed entirely in the base field. -/
def checks (H : Matrix (Fin r) (Fin n) F) (c : Vec F D) (b : ℕ) :
    Matrix (Tests n r b D) (Fin n × Fin n) F :=
  Matrix.of fun t ij =>
    match t with
    | .inl (i,k) => if i = ij.1 then H k ij.2 else 0
    | .inr (j,a,d) => if j = ij.2 then orbit c ((b*j.val+a.val)*ij.1.val) d else 0

theorem Full.transfer [Finite F] (hn : 0 < n) {T : ℕ} (ht : 0 < T)
    (H : Matrix (Fin r) (Fin n) F) (hc : Full c)
    (hd : D = Nat.clog (Nat.card F) (n*n+1)) :
    ∃ L, (∀ M : Square F n, checks H c ((n-1)/(D*T)) *ᵥ flat M = 0 ↔ M ∈ L) ∧
      Transfers (LinearMap.ker H.mulVecLin) T D L := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hpos : 0 < D := hd.symm ▸ Nat.clog_pos hq (by nlinarith)
  have hbound : n*n+1 ≤ Nat.card F ^ D := hd.symm ▸ Nat.le_pow_clog hq _
  obtain ⟨K,_,_,_,α,γ,hK,hγ,ev,ho⟩ := hc.represents hpos
  let b := (n-1)/(D*T)
  have eq : checks H c b = equations H α γ b := by
    ext t ij
    rcases t with t | ⟨j,a,d⟩
    · rfl
    simp only [checks,equations,Matrix.of_apply,← pow_mul,ev]
  refine ⟨space (LinearMap.ker H.mulVecLin) γ b,fun M => ?_,?_⟩
  · rw [eq]; exact equations_iff _ _ _ _
  · have hh := reduction (LinearMap.ker H.mulVecLin) γ hγ hn ht (b:=b)
      (by rw [hK]) (fun i hi j hj => ho i (by omega) j (by omega))
    rw [hK] at hh
    exact hh

end HardRank.Orbit
#print axioms HardRank.Orbit.Full.represents
#print axioms HardRank.Orbit.Full.transfer
