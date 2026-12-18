import UFrameRead
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section

variable {T I : Type} [Field T] {b h : ℕ}

abbrev RowId (b : ℕ) := Fin (arity (3*b))
abbrev Power (b : ℕ) := Fin (degree b+1)
abbrev Cell (b h : ℕ) := RowId b × Power b × Power b × Fin (digitsWidth b h)
abbrev Component (b h : ℕ) := RowId b × Power b × Fin (digitsWidth b h + (degree b+1)*h)
abbrev Check (T : Type) (b h : ℕ) := Cell b h ⊕ Eqn × T

def atCell (a : Outer.Array T b h) (c : Cell b h) := a c.1 c.2.1 c.2.2.1 c.2.2.2
def atComponent (a : Outer.Image T b h) (c : Component b h) := a c.1 c.2.1 c.2.2

def blank (E : Address T I b) (site : Site T (3*b)) (c : Cell b h) :=
  match site.val.1 with
  | none => c.2.1 ≠ 0 ∨ c.2.2.1 ≠ 0
  | some (i,j) => i = j ∧ (c.2.2.1 ≠ 0 ∨ (c.2.1 ≠ 0 ∧ i.val ∈ E.out c.1))

theorem point_blank (a : Outer.Array T b h) :
    (∀ c : Cell b h, (c.2.1 ≠ 0 ∨ c.2.2.1 ≠ 0) → atCell a c = 0) ↔ SparsePoint a := by
  constructor
  · intro ha j k i hi; exact funext fun t => ha (j,k,i,t) hi
  · intro ha c hc; exact congrFun (ha _ _ _ hc) c.2.2.2

theorem line_flat [Fintype T] (hh : 0 < h) (hp : degree b + 1 ≤ Fintype.card T)
    (a : Outer.Array T b h) (j : RowId b) :
    (∀ t u, lineValue h a t j = lineValue h a u j) ↔ ∀ k, k ≠ 0 → a j k 0 = 0 := by
  let f := orient true a j 0
  have hc (z y : Polynomial T) : series (fun k : Power b => if k = 0 then y else 0) z = y := by
    simp [series,ite_mul]
  constructor
  · intro ht k hk
    let g := fun i : Power b => if i = 0 then lineValue h a 0 j else 0
    have hfg : f = g := by
      apply agree_coeff hh (Nat.succ_pos _) hp
      intro t
      exact (ht t 0).trans (hc _ _).symm
    apply unroll_inj
    rw [map_zero]
    change f k = 0
    rw [hfg]; exact if_neg hk
  · intro ha t u
    have he : f = fun i : Power b => if i = 0 then f 0 else 0 := by
      funext i; split
      · subst i; rfl
      · change unroll T _ (a j i 0) = 0; rw [ha i (by assumption),map_zero]
    change series f _ = series f _
    rw [he,hc,hc]

theorem line_blank [Fintype T] (hh : 0 < h) (hp : degree b + 1 ≤ Fintype.card T)
    (a : Outer.Array T b h) (S : Set (RowId b)) :
    (∀ c : Cell b h, (c.2.2.1 ≠ 0 ∨ (c.2.1 ≠ 0 ∧ c.1 ∈ S)) → atCell a c = 0) ↔
      Padded a ∧ flat h S a := by
  constructor
  · intro hc
    refine ⟨fun j k i hi => funext fun t => hc (j,k,i,t) (.inl hi),?_⟩
    intro j hj
    exact (line_flat hh hp a j).mpr fun k hk => funext fun t => hc (j,k,0,t) (.inr ⟨hk,hj⟩)
  · rintro ⟨ha,hf⟩ ⟨j,k,i,t⟩ (hi|⟨hk,hj⟩)
    · exact congrFun (ha j k i hi) t
    by_cases hi : i = 0
    · subst i; exact congrFun ((line_flat hh hp a j).mp (hf j hj) k hk) t
    · exact congrFun (ha j k i hi) t

variable [Fintype I] (E : Address T I b) (C : ClauseSet I)
theorem blanks [Fintype T] (hh : 0 < h) (hp : degree b + 1 ≤ Fintype.card T)
    (s : Site T (3*b)) (a : Outer.Array T b h) :
    ((∀ c : Cell b h, blank E s c → atCell a c = 0) ∧
      (s.val.1 = none → E.pointPass C h s.val.2 a)) ↔ E.rules C h s a := by
  unfold blank Address.rules
  cases e : s.val.1 with
  | none => simp only [point_blank,true_implies]
  | some ij =>
    rcases ij with ⟨i,j⟩
    by_cases he : i = j
    · simp only [he,true_and,reduceCtorEq,false_implies,and_true,if_true]
      exact line_blank hh hp a {k | j.val ∈ E.out k}
    · simp [he]

end
end HardRank.Start

#print axioms HardRank.Start.line_flat
#print axioms HardRank.Start.blanks
