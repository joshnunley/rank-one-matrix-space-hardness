import LiftDecode
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.RatFunc.Basic
open AxisFit Transport Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {T K R σ : Type} [Field T] [Field K] [CommRing R] {n B h : ℕ}

abbrev Poly (T : Type) [Field T] (n : ℕ) := MvPolynomial (Fin n) T

theorem substitute_degree (z : σ → Polynomial R) (φ : T →+* Polynomial R)
    (hc : ∀ a, (φ a).natDegree = 0) (hz : ∀ i, (z i).natDegree ≤ h)
    (f : MvPolynomial σ T) (hf : f.totalDegree ≤ B) :
    (eval₂Hom φ z f).natDegree ≤ B*h := by
  rw [as_sum f,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  rw [eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [hc,zero_add,Finsupp.prod]
  apply (Polynomial.natDegree_prod_le _ _).trans
  have hs : (∑ i ∈ a.support, a i) ≤ B := (le_totalDegree ha).trans hf
  apply le_trans _ (Nat.mul_le_mul_right h hs)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hz i))

theorem low_coord (i : ℕ) (hi : i < n) : low n 1 (fun x : Cube K n => coord n i x) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      exact ⟨fun a => low_const a,fun _ =>
        ⟨Polynomial.X,by simp,fun a => Polynomial.eval_X (x:=a)⟩⟩
    | succ i =>
      exact ⟨fun _ => ih _ (by omega : i < n), fun y =>
        ⟨Polynomial.C (coord n i y),by simp,fun _ => Polynomial.eval_C⟩⟩

theorem low_pow {f : Cube K n → K} (h : low n 1 f) (m : ℕ) :
    low n m (fun z => f z ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact low_const _
  | succ m ih =>
    simp only [pow_succ]
    exact low_mul ih h

theorem low_product (s : Finset σ) (k : σ → ℕ) (g : σ → Cube K n → K)
    (h : ∀ i, low n (k i) (g i)) :
    low n (∑ i ∈ s, k i) (fun z => ∏ i ∈ s, g i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact low_const _
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact low_mul (h i) ih

def atCube (φ : T →+* K) (x : Cube K n) : Poly T n →+* K :=
  eval₂Hom φ (fun i : Fin n => coord n i x)

theorem low_atCube (φ : T →+* K) (f : Poly T n) (hf : f.totalDegree ≤ B) :
    low n B (fun x => atCube φ x f) := by
  have he : (fun x => atCube φ x f) =
      fun x => ∑ a ∈ f.support, atCube φ x (monomial a (coeff a f)) := by
    funext x
    rw [← map_sum,← as_sum]
  rw [he]
  apply low_sum
  intro a ha
  simp only [atCube,eval₂Hom_monomial,Finsupp.prod]
  apply low_mono (low_mul (low_const (D:=0) (φ (coeff a f)))
    (low_product a.support a (fun i x => coord n i x ^ a i)
      (fun i => low_pow (low_coord i i.isLt) _)))
  rw [zero_add]
  exact (le_totalDegree ha).trans hf

def vanish (S : Finset T) (i : σ) : MvPolynomial σ T := ∏ t ∈ S, (X i - C t)

theorem prod_degree {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ T) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem vanish_deg (S : Finset T) (i : σ) : (vanish S i).totalDegree ≤ S.card := by
  apply (prod_degree _ _).trans
  have h : ∀ t ∈ S, (X i - C t).totalDegree ≤ 1 :=
    fun t _ => (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X i)
  simpa using sum_le_sum h

theorem quotient [Fintype σ] (S : Finset T) (hs : S.Nonempty) (f : MvPolynomial σ T)
    (hf : f.totalDegree ≤ B) (he : ∀ z : σ → T, (∀ i, z i ∈ S) → eval z f = 0) :
    ∃ g : σ → MvPolynomial σ T, (∀ i, (g i).totalDegree ≤ B) ∧ f = ∑ i, vanish S i * g i := by
  obtain ⟨g,hg,ht⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ => S) (fun _ => hs) f he
  refine ⟨g,?_,ht.trans ?_⟩
  · intro i
    by_cases h : g i = 0
    · simp [h]
    have hn : vanish S i ≠ 0 := prod_ne_zero_iff.mpr fun t _ => by
      apply sub_ne_zero.mpr
      intro heq
      have := congrArg totalDegree heq
      simp at this
    have h1 : (vanish S i * g i).totalDegree ≤ B := (hg i).trans hf
    rw [totalDegree_mul_of_isDomain hn h] at h1
    omega
  · rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype _ _ (by simp)]
    apply sum_congr rfl
    intro i _
    exact mul_comm _ _

end Outer
#print axioms Outer.substitute_degree
#print axioms Outer.low_atCube
#print axioms Outer.quotient
