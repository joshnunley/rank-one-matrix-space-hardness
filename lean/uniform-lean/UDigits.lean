import UFixed

namespace HardRank
noncomputable section
open scoped Classical
variable {K : Type} [Nonempty K]

theorem Numbering.pos (e : Numbering K) : 0 < e.card :=
  Nat.zero_lt_of_lt (e.ix (Classical.arbitrary K)).isLt

def Numbering.digits (e : Numbering K) (d j : ℕ) : Fin d → K :=
  fun i => e.ix.symm ⟨(j / (e.card ^ i.val)) % e.card, Nat.mod_lt _ e.pos⟩

theorem Numbering.covers (e : Numbering K) {d : ℕ} (v : Fin d → K) :
    ∃ j < e.card ^ d, e.digits d j = v := by
  induction d with
  | zero => exact ⟨0,by simp,funext fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨j,hj,ej⟩ := ih (fun i => v i.succ)
    let a := e.ix (v 0)
    refine ⟨a.val + e.card*j,?_,?_⟩
    · rw [Nat.pow_succ']
      have h := Nat.mul_le_mul_left e.card (show j+1 ≤ e.card ^ d from hj)
      rw [Nat.mul_succ] at h
      omega
    · funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · apply e.ix.injective
        simp only [digits,Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [Fin.val_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt a.isLt]
        rfl
      · have h := congrFun ej k
        simp only [digits,Fin.val_succ,Nat.pow_succ',← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ e.pos,Nat.div_eq_of_lt a.isLt,zero_add]
        exact h

theorem Numbering.digits_inj (e : Numbering K) (d : ℕ) :
    Function.Injective (fun j : Fin (e.card^d) => e.digits d j.val) := by
  let : Fintype K := Fintype.ofEquiv _ e.ix.symm
  refine ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩).1
  · intro v
    obtain ⟨j,hj,he⟩ := e.covers v
    exact ⟨⟨j,hj⟩,he⟩
  · simp [Fintype.card_congr e.ix]

variable {X : Type} {A : View X} {n d j : X → ℕ}

/-- Select one successful candidate with its proof. -/
theorem select (hn : NatCan A n) (P : X → ℕ → Prop)
    (exists_hit : ∀ x, ∃ j < n x, P x j)
    (test : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : Y → ℕ}, Access A B u → NatCan B i →
      (∀ y, i y < n (u y)) → Test B (fun y => P (u y) (i y))) :
    ∃ i : X → ℕ, NatCan A i ∧ ∀ x, i x < n x ∧ P x (i x) := by
  let i (x : X) := Nat.find (exists_hit x)
  have hi : ∀ x, i x < n x ∧ P x (i x) := fun x => Nat.find_spec (exists_hit x)
  refine ⟨i,?_,hi⟩
  apply hn.search (fun x => (hi x).1.le)
  intro Y B u j a hj hle
  have hlt := fun y => (hle y).trans_lt (hi (u y)).1
  apply (test a hj hlt).cong
  intro y
  exact ⟨fun h => Nat.find_min' (exists_hit _) ⟨hlt y,h⟩,
    fun h => (le_antisymm h (hle y)) ▸ (hi (u y)).2⟩

theorem NatCan.logDegree (hn : NatCan A n) {q : ℕ} (hq : 1 < q) (hp : ∀ x, 0 < n x) :
    NatCan A fun x => Nat.clog q (n x * n x + 1) := by
  apply ((hn.mul hn).inc).search
  · intro x
    rw [Nat.clog_le_iff_le_pow hq]
    exact (Nat.lt_two_pow_self (n:=n x * n x + 1)).le.trans (Nat.pow_le_pow_left hq _)
  intro Y B u i a hi hle
  have hm := hn.pull a
  have hb : Small B.size (fun y => q^(i y)) := by
    apply (((hm.mul hm).inc).mul (B.lit q)).size.le
    intro y
    exact (Nat.pow_le_pow_right (by omega : 0 < q) (hle y)).trans
      (DistanceRank.field_size_bound hq (hp _) rfl).le
  apply (Test.le (hm.mul hm).inc ((B.lit _).powOfBound hi hb)).cong
  exact fun y => (Nat.clog_le_iff_le_pow hq).symm

variable {L : X → Type} [∀ x, Nonempty (L x)] {e : (x : X) → Numbering (L x)}

theorem can_digits (h : NatCan A (fun x => (e x).card)) (hd : NatCan A d)
    (small : Small A.size (fun x => (e x).card ^ d x)) (hj : NatCan A j) :
    Vector A e (fun x => (e x).digits (d x) (j x)) := by
  apply Vector.tab hd
  intro Y B u i a hi
  have hb := (h.pull a).powOfBound hi ((a.size.trans (small.lift u)).le
    (fun y => Nat.pow_le_pow_right (e (u y)).pos (i y).isLt.le))
  apply NatCan.cong (((hj.pull a).div hb).mod (h.pull a))
  intro y
  simp [Numbering.digits,Numbering.num]

end
end HardRank
#print axioms HardRank.Numbering.covers
#print axioms HardRank.can_digits
#print axioms HardRank.select
