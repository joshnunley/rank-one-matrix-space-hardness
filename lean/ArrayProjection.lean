import CoefficientRows
open AxisFit Transport Shortening Finset Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer

abbrev Label (T : Type) (s B w : ℕ) :=
  Fin s → Fin (B+1) → Fin (B+1) → Fin w → T
abbrev Output (T : Type) (s B w h : ℕ) :=
  Fin s → Fin (B+1) → Fin (w + (B+1)*h) → T

variable {T K : Type} [Field T] [Field K] {s B w h : ℕ}

def cell (a : Label T s B w) (j : Fin s) (i k : Fin (B+1)) := unroll T w (a j i k)

def orient (c : Bool) (a : Label T s B w) (j : Fin s) (k i : Fin (B+1)) :=
  if c then cell a j i k else cell a j k i

def sectionAt (c : Bool) (a : Label T s B w) (j : Fin s) (k : Fin (B+1)) (z : T[X]) :=
  series (orient c a j k) z

def output (h : ℕ) (c : Bool) (t : T) : Label T s B w →ₗ[T] Output T s B w h where
  toFun a j k r := (sectionAt c a j k (node h t)).coeff r
  map_add' := by
    intro a b
    funext j k r
    cases c <;> simp [sectionAt,series,orient,cell,add_mul,sum_add_distrib,coeff_add]
  map_smul' := by
    intro r a
    funext j k l
    cases c <;> simp [sectionAt,series,orient,cell,← Finset.smul_sum,coeff_smul]

def input (h : ℕ) : Label T s B w →ₗ[T] Output T s B w h where
  toFun a j k r := (cell a j k 0).coeff r
  map_add' := by intro a b; funext j k r; simp [cell]
  map_smul' := by intro a b; funext j k r; simp [cell,coeff_smul]

theorem section_degree (hw : 0 < w) (c : Bool) (t : T) (a : Label T s B w)
    (j : Fin s) (k : Fin (B+1)) :
    (sectionAt c a j k (node h t)).natDegree < w + (B+1)*h := by
  apply series_deg hw _ _ _ (node_deg h t).le
  intro i
  cases c <;> exact unroll_nat hw _

theorem section_out (hw : 0 < w) (c : Bool) (t : T) (a : Label T s B w)
    (j : Fin s) (k : Fin (B+1)) :
    unroll T _ (output h c t a j k) = sectionAt c a j k (node h t) :=
  unroll_array (section_degree hw c t a j k)

theorem cell_in (hw : 0 < w) (a : Label T s B w) (j : Fin s) (k : Fin (B+1)) :
    unroll T _ (input (T:=T) (s:=s) (B:=B) (w:=w) h a j k) = cell a j k 0 :=
  unroll_array ((unroll_nat hw _).trans_le (Nat.le_add_right w _))

theorem compare (hw : 0 < w) (c : Bool) (t : T) (a b : Label T s B w) :
    output h c t a = input (T:=T) (s:=s) (B:=B) (w:=w) h b ↔
      ∀ j k, sectionAt c a j k (node h t) = cell b j k 0 := by
  constructor
  · intro he j k
    rw [← section_out hw,he,cell_in hw]
  intro he
  funext j k r
  exact congrArg (fun f : T[X] => f.coeff r) (he j k)

def lineValue (h : ℕ) (a : Label T s B w) (t : T) (j : Fin s) :=
  sectionAt true a j 0 (node h t)

def pointValue (a : Label T s B w) (j : Fin s) := cell a j 0 0

def planeValue (h : ℕ) (a : Label T s B w) (t u : T) (j : Fin s) :=
  series (fun k => sectionAt true a j k (node h t)) (node h u)

theorem plane_reverse (h : ℕ) (a : Label T s B w) (t u : T) (j : Fin s) :
    series (fun k => sectionAt false a j k (node h u)) (node h t) =
      planeValue h a t u j := by
  simp only [planeValue,sectionAt,series,orient,Bool.false_eq_true,if_false,if_true,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

theorem polynomial_line (φ : T[X] →+* K) (h : ℕ) (a : Label T s B w) :
    (fun t j => φ (lineValue h a t j)) ∈ AxisFit.lines (φ ∘ node h) s B := by
  intro j
  let f := φ ∘ orient true a j 0
  refine ⟨unroll K _ f,unroll_small _,fun t => ?_⟩
  rw [unroll_eval (by omega)]
  exact (map_series φ _ _).symm

end Outer
#print axioms Outer.compare
#print axioms Outer.polynomial_line
