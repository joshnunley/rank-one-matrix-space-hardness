import Selectors
open AxisFit Transport Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
deriving instance Fintype for Eqn

def arity (n : ℕ) := 3 + 11*n

def ids (n : ℕ) : (Fin 3 ⊕ Eqn × Fin n) ≃ Fin (arity n) :=
  Fintype.equivOfCardEq (by
    have hh : Fintype.card Eqn = 11 := by decide
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hh,
      Fintype.card_fin]
    rfl)

variable {n b : ℕ} {T I K R S : Type} [Field T] [Fintype I] [Field K]
    [CommRing R] [CommRing S]

def copy (n : ℕ) (c : Fin 3) := ids n (.inl c)
def aux (n : ℕ) (j : Eqn) (i : Fin n) := ids n (.inr (j,i))
def bad (s : Bool) (x : R) : R := if s then 1-x else x

def uses (F : ClauseSet I) (s t u : Bool) (x : Fin 3 → I) := F (x 0) (x 1) (x 2) s t u
def diag (x : Fin 3 → I) := x 0 = x 1 ∧ x 0 = x 2

namespace Address
variable (E : Address T I b) (F : ClauseSet I)

def out (i : Fin (arity (3*b))) : Set ℕ :=
  match (ids (3*b)).symm i with
  | .inl c => E.outside c
  | .inr _ => ∅

section
omit [Field T] [Fintype I]
theorem out_copy (c : Fin 3) : E.out (copy (3*b) c) = E.outside c := by
  simp only [copy,out,Equiv.symm_apply_apply]

theorem out_aux (j : Eqn) (i : Fin (3*b)) : E.out (aux (3*b) j i) = ∅ := by
  simp only [aux,out,Equiv.symm_apply_apply]

theorem out_lt (a : Fin (arity (3*b))) (i : ℕ) (h : i ∈ E.out a) : i < 3*b := by
  unfold out at h
  split at h
  · exact h.choose
  · contradiction

end

def reader (φ : T →+* K) (hb : 0 < b) :
    Reader K F (3*b) (arity (3*b)) (6*b*b) where
  first := copy (3*b) 0
  second := copy (3*b) 1
  third := copy (3*b) 2
  index a b c := E.index φ (triple a b c)
  outside := E.out
  firstMoves := by
    intro a b c
    rw [out_copy]
    exact E.moves φ _ _ _ rfl
  secondMoves := by
    intro a b c
    rw [out_copy]
    exact E.moves φ _ _ _ rfl
  thirdMoves := by
    intro a b c
    rw [out_copy]
    exact E.moves φ _ _ _ rfl
  select s t u z := atCube φ z (E.select (uses F s t u))
  selects := by
    intro a b c s t u hf
    rw [E.at_index,E.select_hit _ _ hf,map_one]
  equal₂ z := atCube φ z (E.select diag)
  equal₃ z := atCube φ z (E.select diag)
  diagonal₂ := by
    intro a
    rw [E.at_index,E.select_hit _ _ (show diag (triple a a a) from ⟨rfl,rfl⟩),map_one]
  diagonal₃ := by
    intro a
    rw [E.at_index,E.select_hit _ _ (show diag (triple a a a) from ⟨rfl,rfl⟩),map_one]
  divisor i z := atCube φ z (vanish E.box i)
  vanishes := by
    intro i a b c
    rw [E.at_index,vanish,map_prod,prod_eq_zero (E.slot_mem (triple a b c) i)
      (by rw [map_sub,eval_C,eval_X,sub_self]),map_zero]
  quotient := aux (3*b)
  selectDeg := fun _ _ _ => low_atCube _ _ ((E.select_deg _).trans (by gcongr; norm_num))
  eq₂Deg := low_atCube _ _ ((E.select_deg _).trans (by gcongr; norm_num))
  eq₃Deg := low_atCube _ _ ((E.select_deg _).trans (by gcongr; norm_num))
  divisorDeg := fun i => low_atCube _ _ ((vanish_deg E.box i).trans (by
    rw [E.size]
    nlinarith))

def expression (φ : Poly T (3*b) →+* R) (j : Eqn) (a : Fin 3 → R) : R :=
  match j with
  | .boolean => a 0 * (a 0 - 1)
  | .agree₂ => φ (E.select diag) * (a 0 - a 1)
  | .agree₃ => φ (E.select diag) * (a 0 - a 2)
  | .clause s t u => φ (E.select (uses F s t u)) * bad s (a 0) * bad t (a 1) * bad u (a 2)

def check (φ : Poly T (3*b) →+* R) (j : Eqn) (x : Fin (arity (3*b)) → R) :=
  E.expression F φ j (x ∘ copy (3*b)) - ∑ i, φ (vanish E.box i) * x (aux (3*b) j i)

theorem residual (φ : T →+* K) (hb : 0 < b) (z : Cube K (3*b)) (j : Eqn)
    (x : Fin (arity (3*b)) → K) :
    (E.reader F φ hb).residual j z x = E.check F (atCube φ z) j x := by
  cases j <;> rfl

theorem map_expression (φ : Poly T (3*b) →+* R) (ψ : R →+* S) (j : Eqn) (a : Fin 3 → R) :
    ψ (E.expression F φ j a) = E.expression F (ψ.comp φ) j (ψ ∘ a) := by
  have h (s : Bool) (x : R) : ψ (bad s x) = bad s (ψ x) := by cases s <;> simp [bad]
  cases j <;> simp only [expression,map_sub,map_one,map_mul,h,Function.comp_apply,RingHom.comp_apply]

theorem map_check (φ : Poly T (3*b) →+* R) (ψ : R →+* S) (j : Eqn)
    (x : Fin (arity (3*b)) → R) :
    ψ (E.check F φ j x) = E.check F (ψ.comp φ) j (ψ ∘ x) := by
  rw [check,check,map_sub,map_expression,map_sum]
  simp only [map_mul,RingHom.comp_apply,Function.comp_apply,Function.comp_assoc]

end Address
end Outer
#print axioms Outer.Address.reader
#print axioms Outer.Address.map_check
