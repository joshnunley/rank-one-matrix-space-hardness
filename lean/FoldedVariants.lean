import DistanceRank
/- Optional arithmetic for the rectangular variant, followed by the
   product-of-polynomials ingredients used in v0.1.0. The square transfer
   in DistanceRank now obtains its common factor by rank-nullity. -/
open Polynomial Matrix Module
namespace FoldedRank
variable {K : Type*} [Field K] {r n b s : ℕ}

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

theorem bernoulli (Q R : ℕ) : 1 + R * Q ≤ (Q + 1) ^ R := by
  induction R with
  | zero => simp
  | succ i hi =>
    rw [pow_succ]
    exact le_trans (by nlinarith [Nat.zero_le (i * Q * Q)])
      (Nat.mul_le_mul_right (Q + 1) hi)

/-- After clearing denominators, the exact support bound needed for
the optional averaging argument. Here q is the field size and r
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

end FoldedRank

namespace DistanceRank
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

theorem atPoint_coeff (P : F[X]) (x : E) (hd : P.natDegree < n) :
    atPoint x (fun i : Fin n => P.coeff i.val) = aeval x P := by
  rw [atPoint, aeval_def, eval₂_eq_sum_range' _ hd]
  exact Fin.sum_univ_eq_sum_range (fun i => algebraMap F E (P.coeff i) * x^i) n

end DistanceRank

#print axioms FoldedRank.tall_bound
#print axioms FoldedRank.averaging
#print axioms FoldedRank.locator
#print axioms DistanceRank.atPoint_coeff
