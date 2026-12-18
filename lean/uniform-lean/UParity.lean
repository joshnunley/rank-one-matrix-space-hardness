import UOrder
import TableCode
noncomputable section
namespace HardRank.Fibers
open TableCode WeightedTables Matrix
open scoped Classical

variable {I V J : Type} (F : Type) [Field F]

def pick (i : I) (f : V → V) (b : V) (x : I × V) : F :=
  if i = x.1 ∧ f x.2 = b then 1 else 0

variable (C : Checks I V J V)

def entry : ((I × V) ⊕ (J × V)) → I × V → F
  | .inl y, x => if y = x ∧ ¬C.allowed y.1 y.2 then 1 else 0
  | .inr (j,b), x => pick F (C.left j) (C.lhs j) b x - pick F (C.right j) (C.rhs j) b x

variable [Fintype I] [Fintype V] {F}
theorem pick_sum (i : I) (f : V → V) (b : V) (v : I × V → F) :
    (∑ x, pick F i f b x * v x) = push f (fun a => v (i,a)) b := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp [pick,push]
  · intro j _ hj; simp [pick,Ne.symm hj]
  · simp

theorem entry_iff (v : I × V → F) :
    (∀ z, ∑ x, entry F C z x * v x = 0) ↔ Valid C (fun i a => v (i,a)) := by
  have h1 (y : I × V) : (∑ x, entry F C (.inl y) x * v x) =
      if C.allowed y.1 y.2 then 0 else v y := by
    rw [Finset.sum_eq_single y]
    · by_cases h : C.allowed y.1 y.2 <;> simp [entry,h]
    · intro z _ hz; simp [entry,Ne.symm hz]
    · simp
  have h2 (j : J) (b : V) : (∑ x, entry F C (.inr (j,b)) x * v x) =
      push (C.lhs j) (fun a => v (C.left j,a)) b -
      push (C.rhs j) (fun a => v (C.right j,a)) b := by
    simp only [entry,sub_mul,Finset.sum_sub_distrib,pick_sum]
  constructor
  · intro h
    constructor
    · intro i a ha
      simpa only [h1,if_neg ha] using h (.inl (i,a))
    intro j
    funext b
    exact sub_eq_zero.mp ((h2 j b).symm.trans (h (.inr (j,b))))
  · rintro ⟨hp,hq⟩ (⟨i,a⟩|⟨j,b⟩)
    · rw [h1]; split
      · rfl
      · exact hp i a (by assumption)
    rw [h2]; exact sub_eq_zero.mpr (congrFun (hq j) b)

variable (i : Numbering I) (l : Numbering V) (j : Numbering J)
def cols (i : Numbering I) (l : Numbering V) := i.prod l
def rows (i : Numbering I) (l : Numbering V) (j : Numbering J) :=
  (i.prod l).sum (j.prod l)

def array (F : Type) [Field F] (C : Checks I V J V) (i : Numbering I) (l : Numbering V)
    (j : Numbering J) : Matrix (Fin (rows i l j).card) (Fin (cols i l).card) F :=
  Matrix.of fun z x => entry F C ((rows i l j).ix.symm z) ((cols i l).ix.symm x)

/-- Every formula bit and every failed local test is already accounted for
    in this ordinary parity check matrix. No sparsity assumptions. -/
theorem kernel :
    LinearMap.ker (array F C i l j).mulVecLin = code F (cols i l).ix C := by
  ext v
  rw [LinearMap.mem_ker,mulVecLin_apply,funext_iff]
  change (∀ z, (array F C i l j *ᵥ v) z = 0) ↔
    Valid C (fun k a => (v ∘ (cols i l).ix) (k,a))
  rw [← entry_iff]
  apply (Equiv.forall_congr (rows i l j).ix.symm _)
  intro z
  rw [mulVec,dotProduct]
  rw [← Equiv.sum_comp (cols i l).ix]
  simp [array]

end HardRank.Fibers
#print axioms HardRank.Fibers.kernel
