import RankEquations

/- A certificate for the small extension. Search only a length-D vector over F.
   The test uses the orbit of its companion map, never extension arithmetic. -/
noncomputable section
namespace HardRank.Orbit
open Module Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E] {D : ℕ}

abbrev Vec (F : Type) (D : ℕ) := Fin D → F

def unit (F : Type) [Field F] (D i : ℕ) : Vec F D :=
  fun k => if i = k.val then 1 else 0

def move (c : Vec F D) (i : Fin D) : Vec F D :=
  if i.val+1 < D then unit F D (i.val+1) else c

def advance (c v : Vec F D) : Vec F D := ∑ i, v i • move c i

def orbit (c : Vec F D) : ℕ → Vec F D
  | 0 => unit F D 0
  | i+1 => advance c (orbit c i)

def eval (F : Type) [Field F] [Algebra F E] (D : ℕ) (γ : E) : Vec F D →ₗ[F] E :=
  ∑ i : Fin D, (LinearMap.proj i).smulRight (γ ^ i.val)

theorem eval_eq (γ : E) (v : Vec F D) :
    eval F D γ v = ∑ i, v i • γ ^ i.val := by
  simp [eval,LinearMap.sum_apply]

theorem eval_unit (F : Type) [Field F] [Algebra F E] (γ : E) {i : ℕ} (hi : i < D) :
    eval F D γ (unit F D i) = γ ^ i := by
  rw [eval_eq,Finset.sum_eq_single_of_mem (⟨i,hi⟩ : Fin D) (Finset.mem_univ _)]
  · simp [unit]
  intro j _ ne
  have hn : i ≠ j.val := fun h => ne (Fin.ext h.symm)
  simp [unit,hn]

theorem eval_orbit (γ : E) {c : Vec F D} (hd : 0 < D) (hc : eval F D γ c = γ^D)
    (i : ℕ) : eval F D γ (orbit c i) = γ^i := by
  induction i with
  | zero => exact eval_unit F γ hd
  | succ i ih =>
    have hm (j : Fin D) : eval F D γ (move c j) = γ^j.val * γ := by
      rw [← pow_succ]
      unfold move
      split
      · exact eval_unit F _ (by assumption)
      · rw [hc,show j.val+1 = D by omega]
    rw [orbit,advance,map_sum,pow_succ,← ih,eval_eq γ (orbit c i),Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,hm,smul_mul_assoc]

theorem recurrence (F : Type) [Field F] [Algebra F E] [FiniteDimensional F E]
    (γ : E) (he : finrank F E = D) : ∃ c : Vec F D, eval F D γ c = γ^D := by
  let r : F[X] := X^D %ₘ minpoly F γ
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) γ)
  have hr : r.natDegree < D :=
    (natDegree_modByMonic_lt _ hm (minpoly.ne_one F γ)).trans_le
      ((minpoly.natDegree_le (A:=F) γ).trans_eq he)
  have ha : aeval γ r = γ^D := by
    simp [r,modByMonic_eq_sub_mul_div,minpoly.aeval]
  refine ⟨fun i => r.coeff i.val,?_⟩
  rw [← ha,eval_eq]
  conv => rhs; rw [r.as_sum_range_C_mul_X_pow' hr,← Fin.sum_univ_eq_sum_range]
  simp [Algebra.smul_def]

def poly (c : Vec F D) : F[X] := X^D - ∑ i, C (c i) * X^i.val

theorem poly_degree (c : Vec F D) (hd : 0 < D) : (poly c).natDegree = D := by
  apply (natDegree_sub_eq_left_of_natDegree_lt _).trans (natDegree_X_pow D)
  rw [natDegree_X_pow]
  have h : (∑ i, C (c i) * X^i.val).natDegree ≤ D-1 := by
    apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

/-- The last index names zero. -/
def table (c : Vec F D) (i : Fin (Nat.card F ^ D)) : Vec F D :=
  if i.val < Nat.card F ^ D - 1 then orbit c i.val else 0

def Full (c : Vec F D) :=
  Function.Injective (table c) ∧ orbit c (Nat.card F ^ D - 1) = unit F D 0

theorem onto [Finite F] {c : Vec F D} (h : Function.Injective (table c)) :
    Function.Surjective (table c) := by
  classical
  let : Fintype F := Fintype.ofFinite _
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h,?_⟩).2
  simp [Vec,Nat.card_eq_fintype_card]

theorem exists_full (F : Type) [Field F] [Finite F] (hd : 0 < D) :
    ∃ c : Vec F D, Full c := by
  let : NeZero D := ⟨hd.ne'⟩
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let K := FiniteField.Extension F p D
  have he : finrank F K = D := FiniteField.finrank_extension F p D
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  let γ : K := g.val
  have hγ : γ ≠ 0 := g.ne_zero
  have ho : orderOf g = Nat.card F ^ D - 1 := by
    rw [hg,Nat.card_units,show Nat.card K = _ from FiniteField.natCard_extension F p D]
  obtain ⟨c,hc⟩ := recurrence F γ he
  have ev := eval_orbit γ hd hc
  have ht : Function.Injective (eval F D γ ∘ table c) := by
    intro i j heq
    simp only [Function.comp_apply,table] at heq
    split at heq <;> split at heq
    · rename_i hi hj
      rw [ev,ev] at heq
      exact Fin.ext (pow_injOn_Iio_orderOf (x:=g) (hi.trans_eq ho.symm)
        (hj.trans_eq ho.symm) (Units.ext (by simpa only [Units.val_pow_eq_pow_val] using heq)))
    · rw [ev,map_zero] at heq
      exact (pow_ne_zero _ hγ heq).elim
    · rw [ev,map_zero] at heq
      exact (pow_ne_zero _ hγ heq.symm).elim
    · apply Fin.ext; omega
  have hi := Function.Injective.of_comp ht
  refine ⟨c,hi,?_⟩
  have hinj : Function.Injective (eval F D γ) := by
    intro x y h
    obtain ⟨i,rfl⟩ := onto hi x
    obtain ⟨j,rfl⟩ := onto hi y
    exact congrArg _ (ht h)
  apply hinj
  rw [ev,eval_unit F γ hd,pow_zero,← ho]
  simpa only [γ,Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val (pow_orderOf_eq_one g)

end HardRank.Orbit
#print axioms HardRank.Orbit.exists_full
