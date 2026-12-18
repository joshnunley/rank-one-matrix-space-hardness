import UQuant
import RankEquations

/- Enumerate a selected subset of an input-dependent interval, without
   assuming that Fintype.equivFin is an algorithm. -/
namespace HardRank
noncomputable section
open scoped Classical
namespace Pack
variable {n : ℕ} (P : Fin n → Prop)

def count : ℕ → ℕ
  | 0 => 0
  | j+1 => count j + if h : j < n then (if P ⟨j,h⟩ then 1 else 0) else 0

def size := count P n

theorem inc (j : Fin n) (h : P j) : count P (j.val+1) = count P j.val + 1 := by
  rw [count,dif_pos j.isLt,if_pos h]

theorem mono : Monotone (count P) :=
  monotone_nat_of_le_succ fun i => by rw [count]; omega

theorem small (i : ℕ) : count P i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [count]; split <;> (try split) <;> omega

theorem lt {j : Fin n} (h : P j) {k : ℕ} (hk : j.val < k) : count P j.val < count P k := by
  have hh := mono P (show j.val+1 ≤ k from hk)
  rw [inc P j h] at hh
  exact hh

theorem unique {i j : Fin n} (hi : P i) (hj : P j) (e : count P i.val = count P j.val) :
    i = j := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (ne_of_lt (lt P hi h) e).elim
  · exact Fin.ext h
  · exact (ne_of_lt (lt P hj h) e.symm).elim

theorem has (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i < count P k) :
    ∃ j, P j ∧ count P j.val = i := by
  induction k with
  | zero => simp [count] at hi
  | succ k ih =>
    by_cases h : i < count P k
    · exact ih (by omega) h
    rw [count,dif_pos (show k < n by omega)] at hi
    split at hi
    · exact ⟨⟨k,by omega⟩,by assumption,by dsimp only; omega⟩
    · omega

def nth (i : Fin (size P)) : Fin n :=
  Classical.choose (has P n le_rfl i.val i.isLt)

theorem spec (i : Fin (size P)) : P (nth P i) ∧ count P (nth P i).val = i.val :=
  Classical.choose_spec (has P n le_rfl i.val i.isLt)

theorem injective : Function.Injective (nth P) := by
  intro i j h
  apply Fin.ext
  rw [← (spec P i).2,← (spec P j).2,h]

theorem covers (j : Fin n) (h : P j) : ∃ i, nth P i = j := by
  let i : Fin (size P) := ⟨count P j.val,lt P h j.isLt⟩
  exact ⟨i,unique P (spec P i).1 h (spec P i).2⟩

end Pack

variable {X : Type} {A : View X} {n k : X → ℕ}
    {P : (x : X) → Fin (n x) → Prop}

def Selectors (A : View X) {n : X → ℕ} (P : (x : X) → Fin (n x) → Prop) :=
  ∀ {Y : Type} {B : View Y} {u : Y → X} (i : (y : Y) → Fin (n (u y))),
    Access A B u → NatCan B (fun y => (i y).val) → Test B (fun y => P (u y) (i y))

namespace Selectors
theorem pull {Y : Type} {B : View Y} {u : Y → X} (h : Selectors A P) (a : Access A B u) :
    Selectors B (fun y => P (u y)) := fun i b hi => h i (a.trans b) hi

theorem count (h : Selectors A P) (hk : NatCan A k) (hl : ∀ x, k x ≤ n x) :
    NatCan A (fun x => Pack.count (P x) (k x)) := by
  apply hk.iterate (fun x => Pack.count (P x)) (A.lit 0) hk.size
  · exact fun x i hi => (Pack.small (P x) i).trans hi.le
  intro Y B u i a hi hs hlt
  let j (y : Y) : Fin (n (u y)) := ⟨i y,(hlt y).trans_le (hl _)⟩
  have ht := h j a hi
  apply (hs.add (ht.condNat (B.lit 1) (B.lit 0))).cong
  intro y
  rw [Pack.count,dif_pos (j y).isLt]

theorem size (h : Selectors A P) (hn : NatCan A n) :
    NatCan A (fun x => Pack.size (P x)) := h.count hn (fun _ => le_rfl)

theorem nth (h : Selectors A P) (hn : NatCan A n)
    (i : (x : X) → Fin (Pack.size (P x))) (hi : NatCan A fun x => (i x).val) :
    NatCan A (fun x => (Pack.nth (P x) (i x)).val) := by
  apply hn.search (fun x => (Pack.nth (P x) (i x)).isLt.le)
  intro Y B u j a hj hle
  let z (y : Y) : Fin (n (u y)) :=
    ⟨j y,(hle y).trans_lt (Pack.nth (P (u y)) (i (u y))).isLt⟩
  have hs : Selectors B (fun y => P (u y)) := h.pull a
  have hc := hs.count hj fun y => (z y).isLt.le
  apply ((h z a hj).and (Test.eq hc (hi.pull a))).cong
  intro y
  obtain ⟨hz,he⟩ := Pack.spec (P (u y)) (i (u y))
  constructor
  · rintro ⟨hp,hr⟩
    exact (congrArg Fin.val (Pack.unique _ hz hp (he.trans hr.symm))).le
  · intro hl
    have e : z y = Pack.nth (P (u y)) (i (u y)) := Fin.ext (le_antisymm (hle y) hl)
    exact ⟨e.symm ▸ hz,by rw [le_antisymm (hle y) hl,he]⟩

end Selectors
end
end HardRank
#print axioms HardRank.Pack.covers
#print axioms HardRank.Selectors.nth
