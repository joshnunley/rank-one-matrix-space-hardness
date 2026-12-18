import ULoop
namespace HardRank
variable {X Y : Type} {A : View X} {B : View Y} {u : Y → X}
    {f g c : X → Nat} {a b : X → Bool}

theorem NatCan.ifZero (hc : NatCan A c) (hf : NatCan A f) (hg : NatCan A g) :
    NatCan A (fun x => if c x = 0 then f x else g x) := by
  apply (Can.ifZero hc hf hg).cong
  intro x; dsimp only; split <;> rfl

namespace BitCan

theorem pull (ha : BitCan A a) (v : Access A B u) : BitCan B (fun y => a (u y)) :=
  Can.pull (f := fun x => V.bit (a x)) ha v

theorem cong (ha : BitCan A a) (e : ∀ x, a x = b x) : BitCan A b :=
  Can.cong ha fun x => congrArg V.bit (e x)

theorem toNat (ha : BitCan A a) : NatCan A (fun x => (a x).toNat) := ha

theorem cond (ha : BitCan A a) {p q : X → V} (hp : Can A p) (hq : Can A q) :
    Can A (fun x => if a x then p x else q x) := by
  apply (Can.ifZero ha.toNat hq hp).cong
  intro x; cases a x <;> rfl

theorem condNat (ha : BitCan A a) (hf : NatCan A f) (hg : NatCan A g) :
    NatCan A (fun x => if a x then f x else g x) := by
  apply (ha.cond hf hg).cong
  intro x; dsimp only; split <;> rfl

theorem condBit (ha : BitCan A a) {p q : X → Bool} (hp : BitCan A p) (hq : BitCan A q) :
    BitCan A (fun x => if a x then p x else q x) := by
  apply (ha.cond hp hq).cong
  intro x; dsimp only; split <;> rfl

theorem lit (A : View X) (v : Bool) : BitCan A (fun _ => v) := A.lit v.toNat

theorem not (ha : BitCan A a) : BitCan A (fun x => !(a x)) := by
  apply (ha.condBit (lit A false) (lit A true)).cong
  intro x; cases a x <;> rfl

theorem and (ha : BitCan A a) (hb : BitCan A b) : BitCan A (fun x => a x && b x) := by
  apply (ha.condBit hb (lit A false)).cong
  intro x; cases a x <;> rfl

theorem or (ha : BitCan A a) (hb : BitCan A b) : BitCan A (fun x => a x || b x) := by
  apply (ha.condBit (lit A true) hb).cong
  intro x; cases a x <;> rfl

end BitCan

namespace NatCan
theorem add (hf : NatCan A f) (hg : NatCan A g) : NatCan A (fun x => f x + g x) := by
  apply hg.iterate (fun x i => f x + i) hf (hf.size.add hg.size)
  · intro x i hi; omega
  · intro Y B u i _ _ hs _; exact hs.inc

theorem sub (hf : NatCan A f) (hg : NatCan A g) : NatCan A (fun x => f x - g x) := by
  apply hg.iterate (fun x i => f x - i) hf hf.size
  · intro x i hi; omega
  · intro Y B u i _ _ hs _
    exact hs.dec.cong fun y => Nat.sub_sub _ _ _

theorem mul (hf : NatCan A f) (hg : NatCan A g) : NatCan A (fun x => f x * g x) := by
  apply hg.iterate (fun x i => f x * i) (A.lit 0) (hf.size.mul hg.size)
  · intro x i hi; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hi)
  · intro Y B u i v _ hs _; exact hs.add (hf.pull v)

theorem pow (hf : NatCan A f) (k : Nat) : NatCan A (fun x => f x ^ k) := by
  induction k with
  | zero => exact A.lit 1
  | succ k ih => exact ih.mul hf

theorem powOfBound (hf : NatCan A f) (hg : NatCan A g)
    (hb : Small A.size (fun x => f x ^ g x)) : NatCan A (fun x => f x ^ g x) := by
  apply hg.iterate (fun x i => f x ^ i) (A.lit 1) (hb.add (Small.const _ 1))
  · intro x i hi
    by_cases h : f x = 0
    · cases i <;> simp [h]
    · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hi))
        (Nat.le_succ _)
  · intro Y B u i v _ hs _; exact hs.mul (hf.pull v)

theorem isZero (hf : NatCan A f) : BitCan A (fun x => decide (f x = 0)) := by
  apply (Can.ifZero hf (BitCan.lit A true) (BitCan.lit A false)).cong
  intro x; by_cases h : f x = 0 <;> simp [h]

theorem le (hf : NatCan A f) (hg : NatCan A g) : BitCan A (fun x => decide (f x ≤ g x)) :=
  (hf.sub hg).isZero.cong fun x => by simp [Nat.sub_eq_zero_iff_le]

theorem lt (hf : NatCan A f) (hg : NatCan A g) : BitCan A (fun x => decide (f x < g x)) :=
  (hf.inc.le hg).cong fun _ => rfl

theorem eq (hf : NatCan A f) (hg : NatCan A g) : BitCan A (fun x => decide (f x = g x)) :=
  ((hf.le hg).and (hg.le hf)).cong fun x => by
    by_cases h : f x = g x
    · simp [h]
    · rcases Nat.lt_or_gt_of_ne h with h|h <;> simp [Nat.not_le_of_gt h] <;> omega

theorem min (hf : NatCan A f) (hg : NatCan A g) : NatCan A (fun x => Nat.min (f x) (g x)) :=
  ((hf.le hg).condNat hf hg).cong fun x => by simp [Nat.min_def]

theorem max (hf : NatCan A f) (hg : NatCan A g) : NatCan A (fun x => Nat.max (f x) (g x)) :=
  ((hf.le hg).condNat hg hf).cong fun x => by simp [Nat.max_def]

end NatCan
end HardRank
#print axioms HardRank.NatCan.mul
#print axioms HardRank.NatCan.powOfBound
