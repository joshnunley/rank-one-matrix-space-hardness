import GridDensity
open Finset
open scoped Classical BigOperators
noncomputable section
namespace AxisFit

abbrev ClauseSet (I : Type) := I → I → I → Bool → Bool → Bool → Prop
def Satisfies {I : Type} (C : ClauseSet I) (x : I → Bool) : Prop :=
  ∀ a b c s t u, C a b c s t u → x a = s ∨ x b = t ∨ x c = u

inductive Eqn
  | boolean
  | agree₂
  | agree₃
  | clause (s t u : Bool)

variable {I K T : Type} [Field K] {n m B : ℕ} {C : ClauseSet I}

def falsity (s : Bool) (x : K) : K := if s then 1-x else x

/-- One block is unchanged. The other coordinates may vary. -/
inductive Moves (S : Set ℕ) : Cube K n → Cube K n → Prop
  | refl (z) : Moves S z z
  | step {x y} (i : ℕ) (hi : i ∈ S) (a : K) : Moves S x y → Moves S x (setCoord n i a y)

/-- The eleven scalar checks. Only the selector values needed in
the soundness direction are required at the variable indices. -/
structure Reader (K : Type) [Field K] (C : ClauseSet I) (n m B : ℕ) where
  first : Fin m
  second : Fin m
  third : Fin m
  index : I → I → I → Cube K n
  outside : Fin m → Set ℕ
  firstMoves : ∀ a b c, Moves (outside first) (index a a a) (index a b c)
  secondMoves : ∀ a b c, Moves (outside second) (index b b b) (index a b c)
  thirdMoves : ∀ a b c, Moves (outside third) (index c c c) (index a b c)
  select : Bool → Bool → Bool → Cube K n → K
  selects : ∀ a b c s t u, C a b c s t u → select s t u (index a b c) = 1
  equal₂ : Cube K n → K
  equal₃ : Cube K n → K
  diagonal₂ : ∀ a, equal₂ (index a a a) = 1
  diagonal₃ : ∀ a, equal₃ (index a a a) = 1
  divisor : Fin n → Cube K n → K
  vanishes : ∀ i a b c, divisor i (index a b c) = 0
  quotient : Eqn → Fin n → Fin m
  selectDeg : ∀ s t u, low n B (select s t u)
  eq₂Deg : low n B equal₂
  eq₃Deg : low n B equal₃
  divisorDeg : ∀ i, low n B (divisor i)

namespace Reader
variable (R : Reader K C n m B)

def lhs (j : Eqn) (z : Cube K n) (w : Fin m → K) : K :=
  match j with
  | .boolean => w R.first * (w R.first - 1)
  | .agree₂ => R.equal₂ z * (w R.first - w R.second)
  | .agree₃ => R.equal₃ z * (w R.first - w R.third)
  | .clause s t u => R.select s t u z * falsity s (w R.first) *
      falsity t (w R.second) * falsity u (w R.third)

def residual (j : Eqn) (z : Cube K n) (w : Fin m → K) :=
  R.lhs j z w - ∑ i, R.divisor i z * w (R.quotient j i)

theorem low_false (s : Bool) {f : Cube K n → K} (hf : low n B f) :
    low n B (fun z => falsity s (f z)) := by
  cases s
  · exact hf
  · exact low_sub (low_const 1) hf

theorem low_residual (g : Cube K n → Fin m → K) (hg : ∀ i, low n B (fun z => g z i)) (j : Eqn) :
    low n (4*B) (fun z => R.residual j z (g z)) := by
  apply low_sub
  · cases j with
    | boolean =>
      exact low_mono (low_mul (hg R.first) (low_sub (hg R.first) (low_const 1))) (by omega)
    | agree₂ =>
      exact low_mono (low_mul R.eq₂Deg (low_sub (hg R.first) (hg R.second))) (by omega)
    | agree₃ =>
      exact low_mono (low_mul R.eq₃Deg (low_sub (hg R.first) (hg R.third))) (by omega)
    | clause s t u =>
      exact low_mono (low_mul (low_mul (low_mul (R.selectDeg s t u) (low_false s (hg R.first)))
        (low_false t (hg R.second))) (low_false u (hg R.third))) (by omega)
  · exact low_sum univ (fun i z => R.divisor i z * g z (R.quotient j i))
      fun i _ => low_mono (low_mul (R.divisorDeg i) (hg _)) (by omega)

theorem read (g : Cube K n → Fin m → K)
    (hr : ∀ j z, R.residual j z (g z) = 0)
    (hi : ∀ j, ∀ i ∈ R.outside j, ∀ a z, g (setCoord n i a z) j = g z j) :
    ∃ x, Satisfies C x := by
  have hmove (j : Fin m) {x y} (h : Moves (R.outside j) x y) : g y j = g x j := by
    induction h with
    | refl => rfl
    | step i h a _ ih => exact (hi j i h a _).trans ih
  have hl (j : Eqn) (a b c : I) : R.lhs j (R.index a b c) (g (R.index a b c)) = 0 := by
    simpa [residual,R.vanishes] using hr j (R.index a b c)
  let y := fun a => g (R.index a a a) R.first
  have hb (a : I) : y a = 0 ∨ y a = 1 := by
    simpa [lhs,y,sub_eq_zero] using hl .boolean a a a
  have h₂ (a : I) : g (R.index a a a) R.second = y a := by
    symm
    simpa [lhs,y,R.diagonal₂,sub_eq_zero] using hl .agree₂ a a a
  have h₃ (a : I) : g (R.index a a a) R.third = y a := by
    symm
    simpa [lhs,y,R.diagonal₃,sub_eq_zero] using hl .agree₃ a a a
  let x : I → Bool := fun a => decide (y a = 1)
  have ht (a : I) (s : Bool) (h : falsity s (y a) = 0) : x a = s := by
    cases s <;> rcases hb a with ha | ha <;> simp [falsity,x,ha] at h ⊢
  refine ⟨x,?_⟩
  intro a b c s t u hc
  have he := hl (.clause s t u) a b c
  rw [lhs,R.selects _ _ _ _ _ _ hc,one_mul,hmove _ (R.firstMoves a b c),
    hmove _ (R.secondMoves a b c),hmove _ (R.thirdMoves a b c),h₂,h₃,
    mul_eq_zero,mul_eq_zero] at he
  rcases he with (h|h)|h
  · exact .inl (ht a s h)
  · exact .inr (.inl (ht b t h))
  · exact .inr (.inr (ht c u h))

#print axioms read
end Reader
end AxisFit

/- The uniform construction and the optional projection construction
   use the same signed clause indices. -/
namespace Outer
namespace Penalty
abbrev Bit (s : ℕ) := Fin s × Fin s × Fin s × Bool × Bool × Bool
end Penalty
namespace Input
open Penalty
variable {s : ℕ}

def fresh (s : ℕ) (b : Bool) : Bit (s+1) := (0,0,0,b,b,b)

def sat (x : Fin s → Bool) : Bit s → Prop
  | (i,j,k,u,v,w) => x i = u ∨ x j = v ∨ x k = w

end Input
end Outer
