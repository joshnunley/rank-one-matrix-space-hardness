import USerialize
open Shortening Outer Outer.Parameters

noncomputable section
namespace HardRank

/-- Contract of one deterministic shortening step. The conditions match
    Stage.shorten, with a particular presentation and a specified output. -/
structure Rule (K : Type) [Field K] [Fintype K] (q : ℕ) where
  step : Deck K → ℕ → ℕ → Deck K
  correct : ∀ (D : Deck K) (d t L cap : ℕ) (μ : ℝ), D.d = d+t+t → D.d ≤ L →
    Room K q d t cap μ →
    let Y := step D d t
    Y.d = d+t+4 ∧ D.S.tables ≤ Y.S.tables ∧
    Y.S.count ≤ growth (Fintype.card K) L * D.S.count ∧
    Stage.Replace L cap μ Y.S D.S

namespace Rule
variable {K : Type} [Field K] [Fintype K] {q a c p b u cap L : ℕ} {μ : ℝ}
    (R : Rule K q) (D : Deck K)

def trim (a w : ℕ) := w/(8*a)+5
def rest (a w : ℕ) := w - trim a w - trim a w

def next (a c : ℕ) (R : Rule K q) (D : Deck K) :=
  if (a+8)*c < D.d then R.step D (rest a D.d) (trim a D.d) else D

/-- The iteration count may be an upper bound. Finished stages are frozen. -/
def rounds (a c : ℕ) (R : Rule K q) (D : Deck K) : ℕ → Deck K
  | 0 => D
  | i+1 => next a c R (rounds a c R D i)

theorem running (ha : 1 ≤ a) (hc : 100 ≤ c) (h : Available K q cap L a c μ)
    (hD : D.d ≤ L) (hl : (a+8)*c < D.d) :
    let Y := next a c R D
    D.d = rest a D.d + trim a D.d + trim a D.d ∧
    Room K q (rest a D.d) (trim a D.d) cap μ ∧
    Y.d = D.d - trim a D.d + 4 ∧ Y.d ≤ D.d ∧ D.S.tables ≤ Y.S.tables ∧
      Y.S.count ≤ growth (Fintype.card K) L * D.S.count ∧ Stage.Replace L cap μ Y.S D.S := by
  obtain ⟨d,t,e,ht,ht',hd,hs,he⟩ := split_width ha hc hl
  have hr := h d t (by omega) ht ht' hd
  have h1 : trim a D.d = t := he.symm
  have h2 : rest a D.d = d := by unfold rest; rw [h1]; omega
  have hstep := R.correct D d t L cap μ e hD hr
  rw [next,if_pos hl,h1,h2]
  obtain ⟨hw,hy⟩ := hstep
  have ht5 : 5 ≤ t := by rw [he]; exact Nat.le_add_left _ _
  exact ⟨e,hr,by omega,by omega,hy⟩

theorem bound (ha : 1 ≤ a) (hc : 100 ≤ c) (h : Available K q cap L a c μ)
    (hD : D.d ≤ L) (i : ℕ) :
    let Y := rounds a c R D i
    Y.d ≤ L ∧ D.S.tables ≤ Y.S.tables ∧
      Y.S.count ≤ growth (Fintype.card K) L ^ i * D.S.count := by
  induction i with
  | zero => simp [rounds,hD]
  | succ i ih =>
    let W := rounds a c R D i
    change W.d ≤ L ∧ D.S.tables ≤ W.S.tables ∧
      W.S.count ≤ growth (Fintype.card K) L ^ i * D.S.count at ih
    rw [rounds,pow_succ',mul_assoc]
    by_cases hg : (a+8)*c < W.d
    · obtain ⟨_,_,_,hw,ht,hs,_⟩ := running R W ha hc h ih.1 hg
      exact ⟨hw.trans ih.1,ih.2.1.trans ht,hs.trans (Nat.mul_le_mul_left _ ih.2.2)⟩
    · rw [next,if_neg hg]
      exact ⟨ih.1,ih.2.1,ih.2.2.trans (Nat.le_mul_of_pos_left _
        (by unfold growth; have := Fintype.card_pos (α:=K); positivity))⟩

theorem shift (i : ℕ) :
    rounds a c R D (i+1) = rounds a c R (next a c R D) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (next a c R) ih

/-- A stopped schedule yields exactly as many replacements as the proved
    arithmetic computation. Extra iterations incur no soundness loss. -/
theorem chain (ha : 1 ≤ a) (hc : 100 ≤ c) (h : Available K q cap L a c μ)
    (hD : D.d ≤ L) (fuel : ℕ) (hf : (iterate a c D.d).2 ≤ fuel) :
    let r := (iterate a c D.d).2
    (rounds a c R D fuel).d = (iterate a c D.d).1 ∧
      ∃ Y : ℕ → Stage K, Y 0 = (rounds a c R D fuel).S ∧ Y r = D.S ∧
        ∀ j < r, Stage.Replace L cap μ (Y j) (Y (j+1)) := by
  induction fuel generalizing D with
  | zero =>
    rw [iterate] at hf ⊢
    split at hf
    · simp at hf
    · rename_i hstop
      rw [if_neg hstop]
      exact ⟨rfl,fun _ => D.S,rfl,rfl,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ i ih =>
    by_cases hg : (a+8)*c < D.d
    · let W := next a c R D
      obtain ⟨_,_,hw,hle,_,_,he⟩ := running R D ha hc h hD hg
      have h4 : 4 < D.d := by nlinarith
      have ei : iterate a c D.d = ((iterate a c W.d).1,(iterate a c W.d).2+1) := by
        conv => lhs; rw [iterate,if_pos ⟨hg,h4⟩]
        unfold W
        rw [hw]; rfl
      rw [ei] at hf ⊢
      obtain ⟨hw',Z,hZ,hW,hR⟩ := ih W (hle.trans hD) (Nat.le_of_succ_le_succ hf)
      rw [shift]
      let r := (iterate a c W.d).2
      let Y (j : ℕ) := if j = r+1 then D.S else Z j
      have hy (j : ℕ) (hj : j ≤ r) : Y j = Z j := if_neg (by omega)
      have hy' : Y (r+1) = D.S := if_pos rfl
      refine ⟨hw',Y,(hy 0 (by omega)).trans hZ,hy',?_⟩
      intro j hj
      change j < r+1 at hj
      by_cases e : j = r
      · subst j; rw [hy _ le_rfl,hy',hW]; exact he
      rw [hy _ (by omega),hy _ (by omega)]
      exact hR j (by omega)
    · have hm : next a c R D = D := if_neg hg
      rw [shift,hm]
      apply ih D hD
      rw [iterate,if_neg (show ¬((a+8)*c < D.d ∧ 4 < D.d) from fun z => hg z.1)]
      exact Nat.zero_le _

end Rule
end HardRank
#print axioms HardRank.Rule.bound
#print axioms HardRank.Rule.chain
