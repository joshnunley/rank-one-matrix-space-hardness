import UniformSize

/- The numerical choices can be made by explicit searches.
   The arguments do not depend on a SAT instance or an unknown cutoff. -/
namespace Outer.Parameters
variable {a b p q u s : ℕ}

theorem fourth (hu : 16 ≤ u) : u^4 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    have hh : (16*(u+1))^4 ≤ (17*u)^4 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow,mul_pow] at hh
    rw [pow_succ 2]
    omega

theorem admissible (a s : ℕ) : ∃ u, 20000*a ≤ u ∧ s ≤ (base u)^(base u) := by
  let j := 20000*a+s
  have h := grows j
  exact ⟨j,by unfold j;omega,(show s ≤ base j by unfold j at *;omega).trans
    (Nat.le_self_pow (by omega) _)⟩

def index (a s : ℕ) := Nat.find (admissible a s)
def overhead (a : ℕ) := (base (20000*a))^(base (20000*a))

theorem index_spec (ha : 1 ≤ a) (s : ℕ) :
    let i := index a s
    Large a i (2^i) ∧ s ≤ (base i)^(base i) ∧
      (base i)^(base i) ≤ (overhead a + s)^8 := by
  let i := index a s
  obtain ⟨h1,h2⟩ : 20000*a ≤ i ∧ s ≤ (base i)^(base i) := Nat.find_spec (admissible a s)
  refine ⟨⟨ha,h1,fourth (by omega),le_rfl⟩,h2,?_⟩
  change (base i)^(base i) ≤ _
  rcases h1.eq_or_lt with he|he
  · rw [← he]
    exact (Nat.le_add_right (overhead a) s).trans (Nat.le_self_pow (by decide) _)
  let j := i-1
  have hj : 20000*a ≤ j := by unfold j;omega
  have hn : (base j)^(base j) < s := Nat.lt_of_not_le fun h =>
    Nat.find_min (admissible a s) (show j < i by unfold j;omega) ⟨hj,h⟩
  have h4 : 4 ≤ base j := by have := grows j;omega
  rw [show i = j+1 by unfold j;omega, base_succ]
  exact (between h4).trans (Nat.pow_le_pow_left (hn.le.trans (Nat.le_add_left _ _)) _)

theorem prime_after (n : ℕ) : ∃ z : ℕ, n < z ∧ z.Prime := by
  obtain ⟨z,hz,hp⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨z,hz,hp⟩

def nextPrime (n : ℕ) := Nat.find (prime_after n)

theorem nextPrime_spec {k n : ℕ} (hn : 2 ≤ n) :
    let z := nextPrime (n^k)
    z.Prime ∧ n^k < z ∧ z ≤ n^(k+1) := by
  obtain ⟨hz,hp⟩ := Nat.find_spec (prime_after (n^k))
  obtain ⟨z,hz',h1,h2⟩ := prime_choice (k:=k) hn
  exact ⟨hp,hz,(Nat.find_min' (prime_after (n^k)) ⟨h1,hz'⟩).trans h2⟩

def primes (u : ℕ) : ℕ × ℕ :=
  let p := nextPrime ((base u)^160)
  (p,nextPrime (p^(2^u)))

theorem search (ha : 1 ≤ a) (s : ℕ) :
    let u := index a s
    let b := base u
    let (p,q) := primes u
    Scale a b p q u ∧ s ≤ b^b ∧ p^((a+14)*b) ≤ (overhead a+s)^(8*161*(a+14)) := by
  let i := index a s
  obtain ⟨hi,hs,hh⟩ := index_spec ha s
  have hb : 100 ≤ base i := (hi.b_sizes rfl).1
  obtain ⟨hp,hp1,hp2⟩ := nextPrime_spec (k:=160) (show 2 ≤ base i by omega)
  obtain ⟨hq,hq1,hq2⟩ := nextPrime_spec (k:=2^i) hp.two_le
  exact ⟨⟨hi,rfl,hp,hq,hp1,hp2,hq1,hq2⟩,hs,output_bound hp2 hh⟩

end Outer.Parameters
#print axioms Outer.Parameters.index_spec
#print axioms Outer.Parameters.nextPrime_spec
#print axioms Outer.Parameters.search
