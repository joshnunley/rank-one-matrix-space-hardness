import UQuant
import ScaleSearch

/- Uniformity of the exact searches used in GapSlack, with work measured
   against the unary parameter, not against a supplied search cutoff. -/
namespace HardRank
open Outer.Parameters

variable {X : Type} {A : View X} {f : X → ℕ}

theorem Test.prime (h : NatCan A f) : Test A (fun x => Nat.Prime (f x)) := by
  have hdiv : Test A (fun x => ∀ m, m < f x → ¬m ∣ f x ∨ m = 1) := by
    apply Test.ball h (fun x i => ¬i ∣ f x ∨ i = 1)
    intro Y B u j a hj _
    exact (Test.dvd hj (h.pull a)).not.or (Test.eq hj (B.lit 1))
  apply ((Test.le (A.lit 2) h).and hdiv).cong
  intro x; simp only [Nat.prime_def_lt,imp_iff_not_or]

theorem NatCan.next_prime (h : NatCan A f) (h2 : ∀ x, 2 ≤ f x) :
    NatCan A (fun x => nextPrime (f x)) := by
  apply (h.pow 2).search
  · intro x
    simpa using (nextPrime_spec (k:=1) (h2 x)).2.2
  intro Y B u j a hj hj'
  apply ((Test.lt (h.pull a) hj).and (Test.prime hj)).cong
  intro y
  constructor
  · exact Nat.find_min' (prime_after _)
  · intro hle
    rw [le_antisymm (hj' y) hle]
    exact Nat.find_spec (prime_after _)

variable {a : ℕ}

theorem index_budget (ha : 1 ≤ a) :
    Small id (fun s => (base (index a s)) ^ (base (index a s))) := by
  apply (((Small.const _ (overhead a)).add (Small.input id)).pow 8).le
  exact fun s => (index_spec ha s).2.2

theorem base_le_exp (u : ℕ) : base u ≤ (base u) ^ (base u) :=
  Nat.le_self_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt (grows u))) _

theorem base_mono {i j : ℕ} (h : i ≤ j) : base i ≤ base j :=
  Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h) _

theorem NatCan.scale_index (h : NatCan A f) (ha : 1 ≤ a) :
    NatCan A (fun x => index a (f x)) := by
  have hcap : Small f (fun x => (base (index a (f x)))^(base (index a (f x)))) :=
    (index_budget ha).lift f
  apply h.searchSmall (hcap.le (fun _ => (grows _).le.trans (base_le_exp _)))
  intro Y B u j v hj hj'
  have hhigh := v.size.trans ((h.size.trans hcap).lift u)
  have hsmall : Small B.size (fun y => base (j y)) :=
    hhigh.le fun y => (base_mono (hj' y)).trans (base_le_exp _)
  have hc : NatCan B (fun y => 2 ^ j y) :=
    (B.lit 2).powOfBound hj (hsmall.le fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hb : NatCan B (fun y => base (j y)) := hc.pow 2
  have hbb := hb.powOfBound hb (hhigh.le (fun y => by
    have e := base_mono (hj' y)
    exact (Nat.pow_le_pow_left e _).trans (Nat.pow_le_pow_right
      (Nat.zero_lt_of_lt (grows _)) e)))
  apply ((Test.le (B.lit (20000*a)) hj).and (Test.le (h.pull v) hbb)).cong
  intro y
  constructor
  · exact Nat.find_min' (admissible _ _)
  · intro hle
    rw [le_antisymm (hj' y) hle]
    exact Nat.find_spec (admissible _ _)

/-- The addresses, the two initial fields and the full bound for the count
    of labels at the END of compression can all be computed from unary s. -/
theorem scales_can (h : NatCan A f) (ha : 1 ≤ a) :
    let u := fun x => index a (f x)
    let b := fun x => base (u x)
    let c := fun x => 2 ^ u x
    let p := fun x => (primes (u x)).1
    let q := fun x => (primes (u x)).2
    NatCan A u ∧ NatCan A b ∧ NatCan A c ∧ NatCan A p ∧ NatCan A q ∧
      NatCan A (fun x => b x ^ b x) ∧
      NatCan A (fun x => p x ^ ((a+14)*b x)) := by
  intro u b c p q
  have hu := h.scale_index ha
  have hbig : Small A.size (fun x => b x ^ b x) :=
    h.size.trans ((index_budget ha).lift f)
  have hc : NatCan A c := (A.lit 2).powOfBound hu (hbig.le fun _ =>
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (base_le_exp _))
  have hb : NatCan A b := hc.pow 2
  have hscale : ∀ x, Scale a (b x) (p x) (q x) (u x) := fun x => (search ha (f x)).1
  have hp : NatCan A p := (hb.pow 160).next_prime (fun x =>
    (show 2 ≤ b x from le_trans (by decide) (hscale x).basic.1).trans
      (Nat.le_self_pow (by decide) _))
  have ht : Small A.size (fun x => p x ^ ((a+14)*b x)) :=
    (((A.lit (overhead a)).add h).pow (8*161*(a+14))).size.le fun x => (search ha (f x)).2.2
  have hl : ∀ x, c x ≤ (a+14)*b x := fun x =>
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hpc := hp.powOfBound hc (ht.le fun x =>
    Nat.pow_le_pow_right (hscale x).first.pos (hl x))
  have hq : NatCan A q := hpc.next_prime fun x =>
    (hscale x).first.two_le.trans (Nat.le_self_pow (by unfold c; positivity) _)
  exact ⟨hu,hb,hc,hp,hq,hb.powOfBound hb hbig,hp.powOfBound ((A.lit _).mul hb) ht⟩

theorem scalars (ha : 1 ≤ a) :
    let u := fun s : ℕ => index a (s^a)
    let b := fun s => base (u s)
    let p := fun s => (primes (u s)).1
    let q := fun s => (primes (u s)).2
    Can View.unary (fun s =>
      .pair (.pair (.num (u s)) (.num (b s))) (.pair (.num (p s)) (.num (q s)))) := by
  obtain ⟨hu,hb,_,hp,hq,_⟩ := scales_can ((show NatCan View.unary id from View.unary.arg).pow a) ha
  exact (Can.pair (Can.pair hu hb) (Can.pair hp hq))

end HardRank
#print axioms HardRank.Test.prime
#print axioms HardRank.scalars
