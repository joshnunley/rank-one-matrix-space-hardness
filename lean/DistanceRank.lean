import FoldedRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Data.Nat.Log
open Polynomial Matrix Module

/-!
A finite-dimensional reduction from minimum distance to rank one.
There are no assumptions about the source of the code.
-/

noncomputable section
namespace DistanceRank

variable {F E : Type*} [Field F] [Field E] {n b T : ℕ}

abbrev Word (F : Type*) (n : ℕ) := Fin n → F
abbrev Square (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

/-- A normalized leftmost pivot. -/
def Pivot (v : Word F n) (p : Fin n) : Prop :=
  v p = 1 ∧ ∀ i < p, v i = 0

/-- Produce a spanning list with distinct pivots and length at most the
dimension. This is all we need from Gaussian elimination. -/
theorem echelon (W : Submodule F (Word F n)) :
    ∃ r ≤ finrank F W, ∃ (p : Fin r → Fin n) (u : Fin r → Word F n),
      Function.Injective p ∧ (∀ j, u j ∈ W ∧ Pivot (u j) (p j)) ∧
      ∀ w ∈ W, ∃ c : Fin r → F, w = ∑ j, c j • u j := by
  classical
  let S : Set (Fin n) := {i | ∃ w ∈ W, w i ≠ 0}
  by_cases h : S.Nonempty
  · obtain ⟨i, ⟨v, hv, hvi⟩, hi⟩ := Set.exists_min_image S id (Set.toFinite S) h
    let z := (v i)⁻¹ • v
    have hz : z ∈ W := W.smul_mem _ hv
    have hzi : z i = 1 := inv_mul_cancel₀ hvi
    have hzp : Pivot z i := by
      refine ⟨hzi, fun j hj => ?_⟩
      by_contra hne
      exact (not_le.mpr hj) (hi j ⟨z, hz, hne⟩)
    let f : Word F n →ₗ[F] F := LinearMap.proj i
    let W' := W ⊓ LinearMap.ker f
    have hlt : W' < W := by
      refine lt_of_le_not_ge inf_le_left (fun hle => ?_)
      have hz0 : z i = 0 := (hle hz).2
      exact one_ne_zero (hzi.symm.trans hz0)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨r, hr, p, u, hp, hu, hw⟩ := echelon W'
    refine ⟨r+1, by omega, Fin.cons i p, Fin.cons z u, ?_, ?_, ?_⟩
    · have hne (j : Fin r) : p j ≠ i := by
        intro he
        have hz0 : u j i = 0 := (hu j).1.2
        have hone := (hu j).2.1
        rw [he, hz0] at hone
        exact zero_ne_one hone
      intro a b' he
      cases a using Fin.cases <;> cases b' using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] at he
      · rfl
      · exact (hne _ he.symm).elim
      · exact (hne _ he).elim
      · exact congrArg Fin.succ (hp he)
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨hz, hzp⟩
      | succ j => exact ⟨(hu j).1.1, (hu j).2⟩
    · intro w hw'
      have hx : w - w i • z ∈ W' := by
        refine ⟨W.sub_mem hw' (W.smul_mem _ hz), ?_⟩
        change w i - w i * z i = 0
        rw [hzi, mul_one, sub_self]
      obtain ⟨c, hc⟩ := hw _ hx
      refine ⟨Fin.cons (w i) c, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hc, add_sub_cancel]
  · refine ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0,
      (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_⟩
    intro w hw
    refine ⟨Fin.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    funext i
    exact by_contra fun hi => h ⟨i,w,hw,hi⟩
termination_by finrank F W

variable [Algebra F E]

/-- Evaluate a coefficient column, in increasing order of exponents. -/
def atPoint (x : E) (v : Word F n) : E :=
  ∑ i, algebraMap F E (v i) * x ^ i.val

theorem evalSum (x : E) (f : Fin n → E[X]) :
    eval x (∑ i, f i) = ∑ i, eval x (f i) :=
  map_sum (evalRingHom x) f Finset.univ

def tailPoly (E : Type*) [Field E] [Algebra F E] (v : Word F n) (p : Fin n) : E[X] :=
  ∑ i, C (algebraMap F E (v i)) * X ^ (i.val - p.val)

theorem tailDegree (v : Word F n) (p : Fin n) :
    (tailPoly E v p).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

theorem tailZero {v : Word F n} {p : Fin n} (hp : Pivot v p) :
    eval 0 (tailPoly E v p) = 1 := by
  rw [tailPoly, evalSum, Finset.sum_eq_single p]
  · simp [hp.1]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · simp [hp.2 i h]
    · simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow (show i.val - p.val ≠ 0 by omega),
        mul_zero]
  · simp

theorem atPoint_tail {v : Word F n} {p : Fin n} (hp : Pivot v p) (x : E) :
    atPoint x v = x ^ p.val * eval x (tailPoly E v p) := by
  rw [atPoint, tailPoly, evalSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i < p
  · simp [hp.2 i hi]
  · rw [eval_mul, eval_C, eval_pow, eval_X, mul_left_comm, ← pow_add,
        Nat.add_sub_of_le (show p.val ≤ i.val by omega)]

theorem atPoint_smul (x : E) (v : Word F n) (c : F) :
    atPoint x (c • v) = algebraMap F E c * atPoint x v := by
  simp [atPoint, Finset.mul_sum, mul_assoc]

theorem atPoint_add (x : E) (v w : Word F n) :
    atPoint x (v + w) = atPoint x v + atPoint x w := by
  simp [atPoint, add_mul, Finset.sum_add_distrib]

theorem atPoint_comb {r : ℕ} (x : E) (c : Fin r → F) (u : Fin r → Word F n)
    (p : Fin r → Fin n) (hp : ∀ j, Pivot (u j) (p j)) :
    atPoint x (∑ j, c j • u j) =
      ∑ j, algebraMap F E (c j) * x ^ (p j).val * eval x (tailPoly E (u j) (p j)) := by
  calc
    _ = ∑ j, atPoint x (c j • u j) := by
      simp only [atPoint, Finset.sum_apply, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [atPoint_smul, atPoint_tail (hp j), mul_assoc]

/-- The complete set of linear equations imposed on the matrix. -/
def space (code : Submodule F (Word F n)) (γ : E) (b : ℕ) :
    Submodule F (Square F n) where
  carrier := {M | (∀ j, M.row j ∈ code) ∧
     ∀ i, ∀ a < b, atPoint (γ ^ (b * i.val + a)) (M.col i) = 0}
  zero_mem' := by
    constructor
    · intro j
      exact code.zero_mem
    · intro i a _
      simp [atPoint]
  add_mem' := by
    intro M N hM hN
    refine ⟨fun j => code.add_mem (hM.1 j) (hN.1 j), ?_⟩
    intro i a ha
    change atPoint _ (M.col i + N.col i) = 0
    rw [atPoint_add, hM.2 _ _ ha, hN.2 _ _ ha, add_zero]
  smul_mem' := by
    intro c M hM
    refine ⟨fun j => code.smul_mem c (hM.1 j), ?_⟩
    intro i a ha
    change atPoint _ (c • M.col i) = 0
    rw [atPoint_smul, hM.2 _ _ ha, mul_zero]

section Support

open scoped Classical

/-- Hamming weight, with no assumptions on the alphabet size. -/
def wt (x : Word F n) : ℕ := (Finset.univ.filter (fun i => x i ≠ 0)).card

/-- Any nonzero row word is supported on the occupied columns. -/
theorem some_row {M : Square F n} (hne : M ≠ 0) :
    ∃ j, M.row j ≠ 0 ∧ wt (M.row j) ≤
      (Finset.univ.filter (fun i => M.col i ≠ 0)).card := by
  have h : ∃ j, M.row j ≠ 0 := by
    by_contra! hh
    apply hne
    ext j i
    exact congrFun (hh j) i
  obtain ⟨j, hj⟩ := h
  refine ⟨j, hj, Finset.card_le_card ?_⟩
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => ?_⟩
  exact (Finset.mem_filter.mp hi).2 (congrFun he j)

theorem span_positive {M : Square F n} (hne : M ≠ 0)
    {r : ℕ} {u : Fin r → Word F n}
    (hw : ∀ w ∈ Submodule.span F (Set.range M.col),
      ∃ c : Fin r → F, w = ∑ j, c j • u j) : 0 < r := by
  by_contra! h
  obtain rfl : r = 0 := by omega
  apply hne
  ext j i
  obtain ⟨c, hc⟩ := hw (M.col i) (Submodule.subset_span ⟨i, rfl⟩)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hc
  exact congrFun hc j

/-- From the column space and the vanishing equations alone, derive
the support bound. Column rank is the Mathlib matrix rank over F. -/
theorem column_support {γ : E} {D : ℕ} {M : Square F n}
    (hγ : γ ≠ 0)
    (ho : ∀ i < max (b*n) n, ∀ j < max (b*n) n, γ^i = γ^j → i = j)
    (hn : 0 < n) (hb : n ≤ (b+1)*(D*T)) (hne : M ≠ 0)
    (hz : ∀ i, ∀ a < b, atPoint (γ ^ (b * i.val + a)) (M.col i) = 0) :
    (Finset.univ.filter (fun i => M.col i ≠ 0)).card ≤ 2*D*T*M.rank := by
  let S := Finset.univ.filter (fun i => M.col i ≠ 0)
  let l : Fin S.card → Fin n := fun t => ((S.equivFin).symm t).val
  have hl : Function.Injective l :=
    Subtype.val_injective.comp (S.equivFin.symm.injective)
  have hne' (t : Fin S.card) : M.col (l t) ≠ 0 :=
    (Finset.mem_filter.mp (S.equivFin.symm t).property).2
  obtain ⟨r, hr, p, u, hp, hu, hw⟩ := echelon (Submodule.span F (Set.range M.col))
  have hr0 := span_positive hne hw
  rw [← Matrix.rank_eq_finrank_span_cols] at hr
  choose c hc using fun t => hw (M.col (l t)) (Submodule.subset_span ⟨_, rfl⟩)
  let v : Fin S.card → Fin r → E := fun t j => algebraMap F E (c t j)
  have hv (t) : v t ≠ 0 := by
    intro h
    apply hne' t
    rw [hc]
    apply Finset.sum_eq_zero
    intro j _
    have hj : c t j = 0 := (algebraMap F E).injective
      ((congrFun h j).trans (map_zero _).symm)
    rw [hj, zero_smul]
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  refine le_trans ?_ (Nat.mul_le_mul_left _ hr)
  apply FoldedRank.square_bound hn hs hb
  apply FoldedRank.blocks γ hγ (by simpa [Nat.sub_add_cancel hn] using ho)
    hr0 (fun j => (p j).val) (fun _ _ h => hp (Fin.ext h))
    (fun j => Nat.le_sub_one_of_lt (p j).isLt)
    (fun j => tailPoly E (u j) (p j)) (fun j => tailZero (hu j).2)
    (fun j => tailDegree _ _) l hl v hv
  intro t a ha
  have eq := hz (l t) a ha
  rw [hc t, atPoint_comb _ _ _ p (fun j => (hu j).2)] at eq
  exact eq

end Support

open scoped Classical
variable {m : ℕ}

theorem rank_one_outer {w : Word F m} {v : Word F n} (hw : w ≠ 0) (hv : v ≠ 0) :
    (vecMulVec w v).rank = 1 := by
  refine Nat.le_antisymm (rank_vecMulVec_le w v) ?_
  rw [rank_eq_finrank_span_cols]
  apply Nat.pos_of_ne_zero
  intro he
  have ht := Submodule.finrank_eq_zero.mp he
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hc : (vecMulVec w v).col j ∈
      Submodule.span F (Set.range (vecMulVec w v).col) :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [ht, Submodule.mem_bot] at hc
  exact (mul_ne_zero hi hj) (congrFun hc i)

/-- If the tests on the occupied columns cost fewer scalars than
the height, a rank-one witness preserves the prescribed right factor. -/
theorem common_factor {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (test : Fin n → Word F m →ₗ[F] W) {v : Word F n} (hv : v ≠ 0)
    (small : wt v * finrank F W < m) :
    ∃ w : Word F m, (vecMulVec w v).rank = 1 ∧ ∀ i, test i ((vecMulVec w v).col i) = 0 := by
  let S := {i : Fin n // v i ≠ 0}
  let f : Word F m →ₗ[F] (S → W) := LinearMap.pi fun i : S => test i.val
  have h : finrank F (S → W) < finrank F (Word F m) := by
    simpa [S,Word,finrank_pi,finrank_pi_fintype,Fintype.card_subtype,wt] using small
  obtain ⟨w,hw,hn⟩ := (LinearMap.ker f).ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt h)
  refine ⟨w,rank_one_outer hn hv,fun i => ?_⟩
  rw [show (vecMulVec w v).col i = v i • w from funext fun j => mul_comm _ _,map_smul]
  by_cases hi : v i = 0
  · rw [hi,zero_smul]
  · have z : test i w = 0 := congrFun (LinearMap.mem_ker.mp hw) ⟨i,hi⟩
    rw [z,smul_zero]

/-- Each column contributes b extension coordinates, or at most bD
scalar equations over the base field. -/
def blockTest (γ : E) (b : ℕ) (i : Fin n) : Word F n →ₗ[F] (Fin b → E) :=
  LinearMap.pi fun a : Fin b =>
    { toFun := atPoint (γ ^ (b * i.val + a.val))
      map_add' := atPoint_add _
      map_smul' := fun c w => by rw [atPoint_smul, Algebra.smul_def]; rfl }

/-- A short base-field word yields a rank-one witness with exactly
that right factor. The extension is used only to impose tests. -/
theorem complete [FiniteDimensional F E] (code : Submodule F (Word F n))
    (γ : E) (hn : 0 < n) (hb : b = (n - 1) / (finrank F E * T))
    {v : Word F n} (hvc : v ∈ code) (hv : v ≠ 0) (hs : wt v ≤ T) :
    ∃ w : Word F n, vecMulVec w v ∈ space code γ b ∧ (vecMulVec w v).rank = 1 := by
  have cost : wt v * finrank F (Fin b → E) < n := by
    rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    calc
      _ ≤ T * (b * finrank F E) := Nat.mul_le_mul_right _ hs
      _ = b * (finrank F E*T) := by ring
      _ ≤ n-1 := hb ▸ Nat.div_mul_le_self _ _
      _ < n := by omega
  obtain ⟨w,hr,h⟩ := common_factor (blockTest γ b) hv cost
  exact ⟨w,⟨fun j => code.smul_mem (w j) hvc,fun i a ha => congrFun (h i) ⟨a,ha⟩⟩,
    hr⟩

/-- A bundle of algebraic guarantees, independent of hardness and cost. -/
def Transfers (code : Submodule F (Word F n)) (T D : ℕ)
    (L : Submodule F (Square F n)) : Prop :=
  (∀ v ∈ code, v ≠ 0 → wt v ≤ T →
    ∃ w : Word F n, vecMulVec w v ∈ L ∧ (vecMulVec w v).rank = 1) ∧
  (∀ M ∈ L, M ≠ 0 →
    ∃ v ∈ code, v ≠ 0 ∧ wt v ≤ 2 * D * T * M.rank)

theorem reduction [FiniteDimensional F E]
    (code : Submodule F (Word F n)) (γ : E) (hγ : γ ≠ 0)
    (hn : 0 < n) (hT : 0 < T) (hb : b = (n-1)/(finrank F E*T))
    (ho : ∀ i < n*n, ∀ j < n*n, γ^i = γ^j → i = j) :
    Transfers code T (finrank F E) (space code γ b) := by
  refine ⟨fun _ h1 h2 h3 => complete code γ hn hb h1 h2 h3, ?_⟩
  intro M hm hne
  have hle : max (b*n) n ≤ n*n := by
    have hb' : b ≤ n := by
      rw [hb]
      exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    exact max_le (Nat.mul_le_mul_right _ hb') (by nlinarith)
  have hm' : n ≤ (b+1)*(finrank F E*T) :=
    FoldedRank.floor_bound (Nat.mul_pos Module.finrank_pos hT) hb
  have hc := column_support (M := M) hγ
    (fun i hi j hj => ho i (hi.trans_le hle) j (hj.trans_le hle))
    hn hm' hne hm.2
  obtain ⟨j, hj, hwt⟩ := some_row hne
  exact ⟨M.row j, hm.1 j, hj, hwt.trans hc⟩

/-- Pick the field and multiplier. No primitive element or vanishing
polynomial hypotheses remain. This is an existence result. -/
theorem finite_transfer [Finite F] (code : Submodule F (Word F n))
    (hn : 0 < n) (hT : 0 < T) :
    ∃ L, Transfers code T (Nat.clog (Nat.card F) (n*n+1)) L := by
  let D := Nat.clog (Nat.card F) (n*n+1)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hD : 0 < D := Nat.clog_pos hq (by nlinarith)
  let : NeZero D := ⟨hD.ne'⟩
  obtain ⟨p, hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let K := FiniteField.Extension F p D
  have hd : finrank F K = D := FiniteField.finrank_extension F p D
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hsize : n*n ≤ orderOf g := by
    rw [hg, Nat.card_units]
    change n*n ≤ Nat.card (FiniteField.Extension F p D) - 1
    rw [FiniteField.natCard_extension]
    have he : n*n+1 ≤ (Nat.card F)^D := Nat.le_pow_clog hq _
    omega
  have ho : ∀ i < n*n, ∀ j < n*n, (g : K)^i = (g : K)^j → i = j := by
    intro i hi j hj he
    apply pow_injOn_Iio_orderOf (x := g) (hi.trans_le hsize) (hj.trans_le hsize)
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using he)
  let b := (n-1)/(finrank F K*T)
  refine ⟨space code (g : K) b, ?_⟩
  have h := reduction code (g : K) g.ne_zero hn hT (b := b) rfl ho
  rw [hd] at h
  exact h

/-- Integer thresholds for a single promise instance. -/
theorem transfer_gap {D k : ℕ} {code : Submodule F (Word F n)}
    {L : Submodule F (Square F n)} (h : Transfers code T D L) :
    ((∃ v ∈ code, v ≠ 0 ∧ wt v ≤ T) → ∃ M ∈ L, M.rank = 1) ∧
    ((∀ v ∈ code, v ≠ 0 → 2*D*T*k < wt v) →
      ∀ M ∈ L, M ≠ 0 → k < M.rank) := by
  constructor
  · rintro ⟨v, hc, hn, ht⟩
    obtain ⟨w, hw⟩ := h.1 v hc hn ht
    exact ⟨_, hw⟩
  · intro hd M hm hn
    obtain ⟨v, hv, hn', hw⟩ := h.2 M hm hn
    by_contra! hk
    exact (not_lt.mpr (hw.trans (Nat.mul_le_mul_left _ hk))) (hd v hv hn')

end DistanceRank

#print axioms DistanceRank.common_factor
#print axioms DistanceRank.complete
#print axioms DistanceRank.finite_transfer
#print axioms DistanceRank.transfer_gap
