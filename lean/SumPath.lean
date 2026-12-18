import OneSpace
open Finset Matrix AxisFit DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Routing
variable {T F I : Type} [Field T] [Field F] {l n m : ℕ}

abbrev Port (T : Type) (l : ℕ) := Option (Fin l × T × Bool)

variable (w : Fin l → T) (x : Fin l → Bool)

def total (k : Fin (l+1)) : T :=
  ∑ j ∈ range k.val, if h : j < l then (if x ⟨j,h⟩ then w ⟨j,h⟩ else 0) else 0

theorem start : total w x 0 = 0 := by simp [total]
theorem advance (j : Fin l) :
    total w x j.succ = total w x j.castSucc + if x j then w j else 0 := by
  simp [total,sum_range_succ,j.isLt]

theorem finish : total w x (Fin.last l) = ∑ j, if x j then w j else 0 :=
  (sum_fin_eq_sum_range (fun j => if x j then w j else 0)).symm

def active : Port T l → Prop
  | none => True
  | some (j,_,b) => b = x j

def onPath : Port T l → Prop
  | none => True
  | some (j,a,b) => a = total w x j.castSucc ∧ b = x j

def send (y : F) (v : Port T l) : F := if onPath w x v then y else 0

def arrive (z : Port T l → F) (k : Fin (l+1)) (a : T) : F :=
  Fin.cases (if a = 0 then z none else 0)
    (fun j => z (some (j,a,false)) + z (some (j,a-w j,true))) k

theorem arrive_zero (z : Port T l → F) (a : T) :
    arrive w z 0 a = if a = 0 then z none else 0 := rfl

theorem arrive_succ (z : Port T l → F) (j : Fin l) (a : T) :
    arrive w z j.succ a = z (some (j,a,false)) + z (some (j,a-w j,true)) := by simp [arrive]

def Law (t : T) (z : Port T l → F) :=
  (∀ j : Fin l, ∀ a : T, arrive w z j.castSucc a =
    z (some (j,a,false)) + z (some (j,a,true))) ∧
  (∀ a, a ≠ t → arrive w z (Fin.last l) a = 0)

def Off (z : Port T l → F) := ∀ v, ¬ active x v → z v = 0

theorem flow (y : F) (k : Fin (l+1)) (a : T) :
    arrive w (send w x y) k a = if a = total w x k then y else 0 := by
  cases k using Fin.cases with
  | zero => simp [arrive_zero,start,send,onPath]
  | succ j =>
    rw [arrive_succ,advance]
    cases h : x j <;> simp [send,onPath,h,sub_eq_iff_eq_add]

theorem pass {t : T} (y : F) (hy : total w x (Fin.last l) ≠ t → y = 0) :
    Law w t (send w x y) ∧ Off x (send w x y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j a
    rw [flow]
    cases h : x j <;> simp [send,onPath,h]
  · intro a ha
    rw [flow]
    split
    · next he => exact hy (he ▸ ha)
    rfl
  rintro (_|⟨j,a,b⟩) hv
  · exact (hv trivial).elim
  exact if_neg fun h => hv h.2

theorem forced {t : T} {z : Port T l → F} (h : Law w t z) (ho : Off x z)
    (j : Fin l) (a : T) (b : Bool) :
    z (some (j,a,b)) = if b = x j then arrive w z j.castSucc a else 0 := by
  have h1 := h.1 j a
  have h2 (b : Bool) (hb : b ≠ x j) : z (some (j,a,b)) = 0 := ho _ hb
  rw [h1]
  cases hx : x j
  · rw [h2 true (by simp [hx]),add_zero]
    cases b <;> simp [h2 true (by simp [hx])]
  rw [h2 false (by simp [hx]),zero_add]
  cases b <;> simp [h2 false (by simp [hx])]

theorem trace_sum {t : T} {z : Port T l → F} (h : Law w t z) (ho : Off x z)
    (k : Fin (l+1)) (a : T) :
    arrive w z k a = if a = total w x k then z none else 0 := by
  induction k using Fin.induction generalizing a with
  | zero => rw [start,arrive_zero]
  | succ j ih =>
    rw [advance,arrive_succ,forced w x h ho,forced w x h ho,ih,ih]
    cases hx : x j <;> simp [sub_eq_iff_eq_add]

theorem unique {t : T} {z : Port T l → F} (h : Law w t z) (ho : Off x z) :
    (total w x (Fin.last l) ≠ t → z none = 0) ∧ z = send w x (z none) := by
  constructor
  · intro hn
    simpa only [trace_sum w x h ho,if_true] using h.2 _ hn
  funext v
  rcases v with _|⟨j,a,b⟩
  · simp [send,onPath]
  rw [forced w x h ho,trace_sum w x h ho]
  by_cases hb : b = x j <;> simp [hb,send,onPath]

end Outer.Routing
#print axioms Outer.Routing.pass
#print axioms Outer.Routing.unique
