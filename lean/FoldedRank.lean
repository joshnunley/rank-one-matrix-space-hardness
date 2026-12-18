import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Matrix

/-!
The support bound for the distance-to-rank reduction. This version uses distinct
lowest exponents after elimination. The scaled determinant at zero
is a Vandermonde determinant. No characteristic assumption is needed.
-/
namespace FoldedRank

variable {K : Type*} [Field K] {r n b s m : ℕ}

theorem degree_bound (A : Matrix (Fin r) (Fin r) K[X])
    (H : ∀ i j, (A i j).natDegree ≤ m) :
    A.det.natDegree ≤ r * m := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have h : (∏ i, A (σ i) i).natDegree ≤ r * m := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun i => (A (σ i) i).natDegree) m (fun i _ => H (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa only [he, one_smul]
  · simpa only [he, Units.neg_smul, one_smul, Polynomial.natDegree_neg]

noncomputable def folded (γ : K) (d : Fin r → ℕ) (g : Fin r → K[X]) :
    Matrix (Fin r) (Fin r) K[X] :=
  Matrix.of fun a j =>
    C ((γ ^ d j) ^ a.val) * (g j).comp (C (γ ^ a.val) * X)

theorem folded_degree (γ : K) (d : Fin r → ℕ) (g : Fin r → K[X])
    (hg : ∀ j, (g j).natDegree ≤ m) :
    (folded γ d g).det.natDegree ≤ r * m := by
  apply degree_bound
  intro a j
  unfold folded
  rw [Matrix.of_apply]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp]
  exact (Nat.mul_le_mul (hg j) ((natDegree_C_mul_le _ _).trans
    (le_of_eq natDegree_X))).trans (by simp)

theorem folded_eval (γ x : K) (d : Fin r → ℕ) (g : Fin r → K[X])
    (a j : Fin r) :
    (evalRingHom x).mapMatrix (folded γ d g) a j =
      (γ ^ d j) ^ a.val * eval (γ ^ a.val * x) (g j) := by
  change eval x (C _ * (g j).comp (C (γ ^ a.val) * X)) = _
  rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]

theorem folded_nonzero (γ : K) (d : Fin r → ℕ) (g : Fin r → K[X])
    (hd : Function.Injective (fun j => γ ^ d j)) (h0 : ∀ j, eval 0 (g j) = 1) :
    (folded γ d g).det ≠ 0 := by
  have he : (evalRingHom (0 : K)).mapMatrix (folded γ d g) =
      (vandermonde fun j => γ ^ d j)ᵀ := by
    ext a j
    rw [folded_eval, mul_zero, h0, mul_one, transpose_apply, vandermonde_apply]
  intro h
  have hz := congrArg (evalRingHom (0 : K)) h
  rw [RingHom.map_det, he, det_transpose, map_zero] at hz
  exact (det_vandermonde_ne_zero_iff.mpr hd) hz

theorem folded_root (γ x : K) (d : Fin r → ℕ) (g : Fin r → K[X])
    (hx : x ≠ 0) (v : Fin r → K) (hv : v ≠ 0)
    (hz : ∀ a : Fin r, ∑ j, v j * (γ ^ a.val * x) ^ d j *
      eval (γ ^ a.val * x) (g j) = 0) :
    IsRoot (folded γ d g).det x := by
  let w := fun j => v j * x ^ d j
  have hw : w ≠ 0 := by
    intro he
    apply hv
    funext j
    exact (mul_eq_zero.mp (congrFun he j)).resolve_right (pow_ne_zero _ hx)
  have hk : (evalRingHom x).mapMatrix (folded γ d g) *ᵥ w = 0 := by
    funext a
    change ∑ j, ((evalRingHom x).mapMatrix (folded γ d g)) a j * w j = 0
    rw [← hz a]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w]
    rw [folded_eval, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (d j)]
    ring
  change evalRingHom x (folded γ d g).det = 0
  rw [RingHom.map_det]
  by_contra h
  exact hw (Matrix.eq_zero_of_mulVec_eq_zero h hk)

/-- Each occupied block of b points supplies b+1-r distinct roots.
The function x lists the first points of the consecutive r-tuples. -/
theorem count (γ : K) (d : Fin r → ℕ) (g : Fin r → K[X])
    (hd : Function.Injective (fun j => γ ^ d j)) (h0 : ∀ j, eval 0 (g j) = 1)
    (hg : ∀ j, (g j).natDegree ≤ m)
    (x : Fin s × Fin (b + 1 - r) → K) (hx : ∀ t, x t ≠ 0)
    (hinj : Function.Injective x) (v : Fin s → Fin r → K) (hv : ∀ i, v i ≠ 0)
    (hz : ∀ t, ∀ a : Fin r, ∑ j, v t.1 j * (γ ^ a.val * x t) ^ d j *
      eval (γ ^ a.val * x t) (g j) = 0) :
    s * (b + 1 - r) ≤ r * m := by
  classical
  have hn := folded_nonzero γ d g hd h0
  have h : (Finset.univ.image x).card ≤ (folded γ d g).det.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro y hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
    exact (Polynomial.mem_roots hn).mpr
      (folded_root γ (x t) d g (hx t) (v t.1) (hv _) (hz t))
  rw [Finset.card_image_of_injective _ hinj] at h
  simpa using h.trans (folded_degree γ d g hg)

/-- This includes r > b and b = 0. -/
theorem square_bound {D T : ℕ} (hn : 0 < n) (hs : s ≤ n)
    (hb : n ≤ (b + 1) * (D * T)) (hc : s * (b + 1 - r) ≤ r * (n - 1)) :
    s ≤ 2 * D * T * r := by
  have he : s * (b + 1) ≤ 2 * r * n := by
    calc
      _ ≤ s * (b + 1 - r + r) := Nat.mul_le_mul_left _ (by omega)
      _ = s * (b + 1 - r) + s * r := Nat.mul_add _ _ _
      _ ≤ r * n + n * r := Nat.add_le_add
        (hc.trans (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_right _ hs)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    s * n ≤ s * ((b + 1) * (D * T)) := Nat.mul_le_mul_left _ hb
    _ = s * (b + 1) * (D * T) := by ring
    _ ≤ 2 * r * n * (D * T) := Nat.mul_le_mul_right _ he
    _ = _ := by ring

theorem tall_bound {T : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : s ≤ n)
    (hc : s * (n + 1 - r) ≤ r * (n * T)) :
    s + 1 ≤ r * T + r := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    (s + 1) * n = s * n + n := by ring
    _ ≤ s * (n + 1 - r + (r - 1)) + n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = s * (n + 1 - r) + s * (r - 1) + n := by ring
    _ ≤ r * (n * T) + n * (r - 1) + n :=
      Nat.add_le_add_right (Nat.add_le_add hc (Nat.mul_le_mul_right _ hs)) _
    _ = _ := by
      have e : r - 1 + 1 = r := by omega
      rw [Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, e]
      ring


theorem block_exponent_lt {i c : ℕ} (hi : i < n) (hc : c < b) :
    b * i + c < b * n := by
  have hm := Nat.mul_le_mul_left b hi
  rw [Nat.mul_succ] at hm
  omega

theorem separate {i j c e : ℕ} (hc : c < b) (he : e < b)
    (h : b * i + c = b * j + e) : i = j ∧ c = e := by
  have h1 := block_exponent_lt (n := j) (i := i) (b := b) (c := c)
  have h2 := block_exponent_lt (n := i) (i := j) (b := b) (c := e)
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have := h1 hij hc
      omega
    · exact hij
    · have := h2 hij he
      omega
  subst j
  exact ⟨rfl, by omega⟩

/-- The input is an echelon basis X^(d j) * g j, with g j normalized at 0.
The column for each occupied block is given by its nonzero coordinates v i.
All that is assumed about it is vanishing on that block. -/
theorem blocks (γ : K) (hγ : γ ≠ 0)
    (horder : ∀ i < max (b * n) (m + 1), ∀ j < max (b * n) (m + 1),
      γ ^ i = γ ^ j → i = j)
    (hr : 0 < r) (d : Fin r → ℕ) (hd : Function.Injective d) (hm : ∀ j, d j ≤ m)
    (g : Fin r → K[X]) (h0 : ∀ j, eval 0 (g j) = 1) (hg : ∀ j, (g j).natDegree ≤ m)
    (l : Fin s → Fin n) (hl : Function.Injective l)
    (v : Fin s → Fin r → K) (hv : ∀ i, v i ≠ 0)
    (hz : ∀ i, ∀ a < b, ∑ j, v i j * (γ ^ (b * (l i).val + a)) ^ d j *
      eval (γ ^ (b * (l i).val + a)) (g j) = 0) :
    s * (b + 1 - r) ≤ r * m := by
  let z := fun t : Fin s × Fin (b + 1 - r) => b * (l t.1).val + t.2.val
  have hc (c : Fin (b + 1 - r)) : c.val < b := by omega
  have hlt (t) : z t < max (b * n) (m + 1) :=
    lt_of_lt_of_le (block_exponent_lt (l t.1).isLt (hc t.2)) (le_max_left _ _)
  have hdi : Function.Injective (fun j => γ ^ d j) := by
    intro i j h
    apply hd
    exact horder _ (by have := hm i; omega) _ (by have := hm j; omega) h
  apply count γ d g hdi h0 hg (fun t => γ ^ z t) (fun _ => pow_ne_zero _ hγ) _ v hv
  · intro t a
    have ha : t.2.val + a.val < b := by omega
    have he : γ ^ a.val * γ ^ z t = γ ^ (b * (l t.1).val + (t.2.val + a.val)) := by
      rw [← pow_add]
      congr 1
      unfold z
      omega
    simp only [he]
    exact hz _ _ ha
  · intro t u h
    obtain ⟨h₁, h₂⟩ := separate (i := (l t.1).val) (j := (l u.1).val)
      (hc t.2) (hc u.2) (horder _ (hlt t) _ (hlt u) h)
    exact Prod.ext (hl (Fin.ext h₁)) (Fin.ext h₂)


theorem bernoulli (Q R : ℕ) : 1 + R * Q ≤ (Q + 1) ^ R := by
  induction R with
  | zero => simp
  | succ i hi =>
    rw [pow_succ]
    exact le_trans (by nlinarith [Nat.zero_le (i * Q * Q)])
      (Nat.mul_le_mul_right (Q + 1) hi)

/-- After clearing denominators, the exact support bound needed for
the averaging argument in Section 5. Here q is the field size and r
is the rank, and the hypothesis hc is supplied by blocks. -/
theorem averaging {T q : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hb : q * r ≤ b)
    (hc : s * (b + 1 - r) ≤ r * (b * T)) :
    s * ((q-1) * q^(r-1)) ≤ r * T * (q^r - 1) := by
  have he : b * ((q - 1) * q^(r-1)) ≤ (b + 1 - r) * (q^r - 1) := by
    obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
    obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hb
    have e : (Q + 1) * (R + 1) + a + 1 - (R + 1) = Q * (R + 1) + 1 + a := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [e, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have eh := bernoulli Q (R + 1)
    have ep : 1 ≤ (Q + 1) ^ R := by have := bernoulli Q R; omega
    have ed : 1 ≤ (Q + 1) ^ (R + 1) := by omega
    let u := Q * (R + 1) + 1 + a
    have ez : u * ((Q + 1) ^ (R + 1) - 1) + u = u * (Q + 1) ^ (R + 1) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ed]
    apply Nat.le_of_add_le_add_right (b := u)
    change _ ≤ u * ((Q + 1) ^ (R + 1) - 1) + u
    rw [ez]
    unfold u
    rw [pow_succ] at eh ⊢
    nlinarith [Nat.mul_le_mul_left a ep]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b by nlinarith)
  calc
    _ = s * (b * ((q-1) * q^(r-1))) := by ring
    _ ≤ s * ((b + 1 - r) * (q^r - 1)) := Nat.mul_le_mul_left _ he
    _ = s * (b + 1 - r) * (q^r - 1) := by ring
    _ ≤ r * (b * T) * (q^r - 1) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

/-- One nonzero base-field polynomial per test point is supplied,
for example its minimal polynomial. Each test is a ring homomorphism
into a common extension field. -/
theorem locator {F : Type*} [Field F] {D T : ℕ}
    (hs : s ≤ T) (hb : b = (n - 1) / (D * T))
    (test : Fin s × Fin b → (F[X] →+* K))
    (p : Fin s × Fin b → F[X])
    (hp : ∀ i, p i ≠ 0) (hd : ∀ i, (p i).natDegree ≤ D)
    (hz : ∀ i, test i (p i) = 0) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ n - 1 ∧ ∀ i, test i P = 0 := by
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.mpr (fun i _ => hp i), ?_, ?_⟩
  · calc
      _ ≤ ∑ i, (p i).natDegree := natDegree_prod_le _ _
      _ ≤ s * b * D := by
        simpa using Finset.sum_le_card_nsmul Finset.univ
          (fun i => (p i).natDegree) D (fun i _ => hd i)
      _ ≤ T * b * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
      _ = b * (D * T) := by ring
      _ ≤ n - 1 := hb ▸ Nat.div_mul_le_self _ _
  · intro i
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i)

theorem floor_bound {D T : ℕ} (h : 0 < D * T)
    (hb : b = (n - 1) / (D * T)) :
    n ≤ (b + 1) * (D * T) := by
  have ht := Nat.lt_mul_div_succ (n - 1) h
  rw [hb, Nat.mul_comm]
  omega

end FoldedRank
#print axioms FoldedRank.count
#print axioms FoldedRank.square_bound
#print axioms FoldedRank.tall_bound
#print axioms FoldedRank.blocks
#print axioms FoldedRank.averaging
#print axioms FoldedRank.locator
#print axioms FoldedRank.floor_bound
