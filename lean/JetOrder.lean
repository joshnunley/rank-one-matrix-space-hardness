import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Jet
variable {K : Type*} [Field K] {p h D l : ℕ}

/-- Ordinary derivatives, including the zeroth. -/
def jet (h : ℕ) (a : K) (f : K[X]) : Fin h → K :=
  fun i => eval a (derivative^[i.val] f)

/-- Add X^D so that no coordinate polynomial vanishes identically.
The shift is common to all labels. -/
def coord (D : ℕ) (f : K[X]) (i : ℕ) : K[X] :=
  derivative^[i] f + X^D

theorem coord_degree {f : K[X]} (hf : f.natDegree < D) (i : ℕ) :
    (coord D f i).natDegree = D := by
  have hp := natDegree_iterate_derivative f i
  unfold coord
  rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

theorem coord_ne {f : K[X]} (hf : f.natDegree < D) (i : ℕ) :
    coord D f i ≠ 0 := by
  intro he
  have ht := coord_degree hf i
  rw [he,natDegree_zero] at ht
  omega

theorem coord_sub (f g : K[X]) (D i : ℕ) :
    coord D f i - coord D g i = derivative^[i] (f-g) := by
  rw [coord, coord, iterate_derivative_sub, add_sub_add_right_eq_sub]

theorem root_bound {u : K[X]} (hu : u ≠ 0) (a : K) :
    u.rootMultiplicity a ≤ u.natDegree := by
  have h := natDegree_le_of_dvd (u.pow_rootMultiplicity_dvd a) hu
  simpa [natDegree_pow] using h

theorem mult_drop [CharP K p] (a : K) {u : K[X]} (hp : u.natDegree < p)
    (i : ℕ) (hi : i < u.rootMultiplicity a) :
    (derivative^[i] u).rootMultiplicity a = u.rootMultiplicity a - i := by
  have hu : u ≠ 0 := by rintro rfl; simp at hi
  induction i with
  | zero => simp
  | succ i ih =>
    have he := ih (by omega)
    have hr := isRoot_iterate_derivative_of_lt_rootMultiplicity (show i < u.rootMultiplicity a by omega)
    rw [Function.iterate_succ_apply',
      derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hr, he]
    · omega
    · rw [he]
      apply mem_nonZeroDivisors_of_ne_zero
      rw [Ne, CharP.cast_eq_zero_iff K p]
      have := root_bound hu a
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- A collision produces a nonzero leading difference in the top
active coordinate. All lower coordinates agree to higher order. -/
theorem leading_difference [CharP K p] (hD : D ≤ p) (hh : h < p)
    {f g : K[X]} (hf : f.natDegree < D) (hg : g.natDegree < D)
    (hne : f ≠ g) (a : K) (ha : jet h a f = jet h a g) (i : Fin h) :
    ∃ (L Q : K[X]), L ≠ 0 ∧ eval a L = 0 ∧ eval a Q ≠ 0 ∧
      coord D f i.val - coord D g i.val = L*Q ∧
      ∀ j < i.val, ∃ R, coord D f j - coord D g j = L*R ∧ eval a R = 0 := by
  let u := f-g
  have hd : u.natDegree < p :=
    (natDegree_sub_le _ _).trans_lt (lt_of_lt_of_le (max_lt hf hg) hD)
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hi : i.val < u.rootMultiplicity a := by
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hu
    · intro j hj
      have he : eval a (derivative^[j] f) = eval a (derivative^[j] g) :=
        congrFun ha ⟨j,by omega⟩
      rw [IsRoot]
      unfold u
      rw [iterate_derivative_sub, eval_sub, he, sub_self]
    · intro m hm hm'
      apply mem_nonZeroDivisors_of_ne_zero
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  let k := u.rootMultiplicity a - i.val
  have hk : 0 < k := by unfold k; omega
  have hm : (derivative^[i.val] u).rootMultiplicity a = k := mult_drop a hd i.val hi
  have hz : derivative^[i.val] u ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_zero] at hm
    omega
  obtain ⟨Q, hQ, hn⟩ :=
    (derivative^[i.val] u).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hz a
  rw [hm] at hQ
  rw [dvd_iff_isRoot, IsRoot] at hn
  refine ⟨(X-C a)^k,Q,pow_ne_zero _ (X_sub_C_ne_zero a),?_,hn,?_,?_⟩
  · simp [hk.ne']
  · rw [coord_sub]; exact hQ
  · intro j hj
    have hpow : (X-C a)^(k+1) ∣ derivative^[j] u :=
      dvd_trans (pow_dvd_pow _ (show k+1 ≤ u.rootMultiplicity a - j by unfold k; omega))
        (pow_sub_dvd_iterate_derivative_of_pow_dvd j (u.pow_rootMultiplicity_dvd a))
    obtain ⟨r, hr⟩ := hpow
    refine ⟨(X-C a)*r,?_,by simp⟩
    rw [coord_sub, ← mul_assoc, ← pow_succ]
    exact hr

/-- A scaled product rule. Keeping w as a multiplier permits w = 0. -/
def First (a : K) (L : K[X]) (w δ : K) (u v : K[X]) (n : ℕ) : Prop :=
  ∃ r, u-v=L*r ∧ eval a r * w = (n:K) * eval a u * δ

variable {a w δ : K} {L u v y z : K[X]} {m n : ℕ}

theorem First.self (u : K[X]) : First a L w δ u u 0 :=
  ⟨0,by simp,by simp⟩

theorem First.mul (hl : eval a L = 0) (hu : First a L w δ u v m)
    (hy : First a L w δ y z n) : First a L w δ (u*y) (v*z) (m+n) := by
  obtain ⟨r,hr,he⟩ := hu
  obtain ⟨s,hs,ht⟩ := hy
  have hv : eval a u = eval a v := sub_eq_zero.mp (by rw [← eval_sub,hr,eval_mul,hl,zero_mul])
  refine ⟨r*y+v*s,?_,?_⟩
  · rw [mul_add,← mul_assoc,← hr,mul_left_comm L v,← hs]
    ring
  · rw [eval_add,eval_mul,eval_mul,eval_mul,← hv,Nat.cast_add]
    calc
      _ = (eval a r*w)*eval a y + eval a u*(eval a s*w) := by ring
      _ = _ := by rw [ht,he]; ring

theorem First.pow (hl : eval a L = 0) (hu : First a L w δ u v m) (k : ℕ) :
    First a L w δ (u^k) (v^k) (m*k) := by
  induction k with
  | zero => simpa using (First.self (a:=a) (L:=L) (w:=w) (δ:=δ) 1)
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.mul_succ]
    exact First.mul hl ih hu

theorem First.prod {ι : Type*} (hl : eval a L = 0) (P R : ι → K[X]) (d : ι → ℕ)
    (hs : ∀ j, First a L w δ (P j) (R j) (d j)) (s : Finset ι) :
    First a L w δ (∏ j ∈ s, P j) (∏ j ∈ s, R j) (∑ j ∈ s, d j) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,sum_empty]; exact First.self _
  | @insert j s hj ih =>
    rw [prod_insert hj,prod_insert hj,sum_insert hj]
    exact First.mul hl (hs j) ih

abbrev Box (h l : ℕ) := Fin (l+1) × (Fin h → Fin (l+1))
def coords (D h : ℕ) (f : K[X]) : Fin h → K[X] := fun i => coord D f i.val
def mix (i : Fin h) (P R : Fin h → K[X]) : Fin h → K[X] :=
  fun j => if i < j then P j else R j
def term (b : Box h l) (P : Fin h → K[X]) : K[X] :=
  X^b.1.val * ∏ j, (P j)^(b.2 j).val
def poly (c : Box h l → K) (P : Fin h → K[X]) : K[X] :=
  ∑ b, C (c b) * term b P
def weight (i : Fin h) (c : Box h l → K) : Box h l → K :=
  fun b => ((b.2 i).val:K)*c b

theorem First.term_rule (hl : eval a L = 0) (i : Fin h) (P R : Fin h → K[X])
    (hs : ∀ j, First a L w δ (P j) (R j) (if j = i then 1 else 0)) (b : Box h l) (t : K) :
    First a L w δ (C t * term b P) (C t * term b R) (b.2 i).val := by
  have hb := First.prod hl (fun j => (P j)^(b.2 j).val) (fun j => (R j)^(b.2 j).val)
    (fun j => (if j = i then 1 else 0) * (b.2 j).val)
    (fun j => First.pow hl (hs j) _) univ
  simpa [term,ite_mul] using
    First.mul hl (First.self (C t)) (First.mul hl (First.self (X^b.1.val)) hb)

theorem weighted_zero (hl : eval a L = 0) (hn : L ≠ 0) (hδ : δ ≠ 0)
    (i : Fin h) (c : Box h l → K) (P R : Fin h → K[X])
    (hs : ∀ j, First a L w δ (P j) (R j) (if j = i then 1 else 0))
    (hp : poly c P = 0) (hr : poly c R = 0) :
    eval a (poly (weight i c) P) = 0 := by
  have hh : ∀ b : Box h l, ∃ r, C (c b) * term b P - C (c b) * term b R = L*r ∧
      eval a r * w = ((b.2 i).val:K) * eval a (C (c b) * term b P) * δ :=
    fun b => First.term_rule hl i P R hs b (c b)
  choose r he hw using hh
  have hz : ∑ b, r b = 0 := by
    apply mul_left_cancel₀ hn
    rw [Finset.mul_sum,mul_zero]
    simp_rw [← he]
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (hp.trans hr.symm)
  apply mul_right_cancel₀ hδ
  change (evalRingHom a) _ * δ = 0 * δ
  rw [poly,map_sum,Finset.sum_mul,zero_mul]
  calc
    _ = ∑ b, eval a (r b) * w := by
      apply sum_congr rfl
      intro b _
      rw [hw]
      change eval a _ * δ = _
      simp [weight, mul_assoc]
    _ = (evalRingHom a) (∑ b, r b) * w := by rw [map_sum,Finset.sum_mul]; rfl
    _ = _ := by rw [hz,map_zero,zero_mul]

theorem collision_root [CharP K p] (hD : D ≤ p) (hh : h < p)
    {f g : K[X]} (hf : f.natDegree < D) (hg : g.natDegree < D)
    (hne : f ≠ g) (a : K) (ha : jet h a f = jet h a g) (i : Fin h)
    (c : Box h l → K) (hp : poly c (coords D h f) = 0)
    (hr : poly c (mix i (coords D h f) (coords D h g)) = 0) :
    eval a (poly (weight i c) (coords D h f)) = 0 := by
  obtain ⟨L,Q,hn,hl,hq,he,ht⟩ := leading_difference hD hh hf hg hne a ha i
  apply weighted_zero (w:=eval a (coord D f i.val)) hl hn hq i c _ _ _ hp hr
  intro j
  rcases lt_trichotomy j i with hji | rfl | hij
  · obtain ⟨R,hR,hr'⟩ := ht j.val hji
    rw [if_neg hji.ne,mix,if_neg hji.not_gt]
    exact ⟨R,hR,by simp [hr']⟩
  · rw [if_pos rfl,mix,if_neg (lt_irrefl _)]
    exact ⟨Q,he,by simp [coords,mul_comm]⟩
  · rw [if_neg hij.ne',mix,if_pos hij]
    exact First.self _

#print axioms collision_root
end Jet
