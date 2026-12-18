import SumPath
open Finset Matrix AxisFit DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Routing
variable {T F I : Type} [Field T] [Field F] {l n m : ℕ}

variable (w : Fin l → T)

theorem add_in (z y : Port T l → F) (k : Fin (l+1)) (a : T) :
    arrive w (z+y) k a = arrive w z k a + arrive w y k a := by
  cases k using Fin.cases with
  | zero =>
    rw [arrive_zero,arrive_zero,arrive_zero]
    split <;> simp
  | succ j =>
    simp only [arrive_succ,Pi.add_apply]
    ring

theorem scale_in (c : F) (z : Port T l → F) (k : Fin (l+1)) (a : T) :
    arrive w (c • z) k a = c * arrive w z k a := by
  cases k using Fin.cases with
  | zero =>
    rw [arrive_zero,arrive_zero]
    split <;> simp
  | succ j => simp only [arrive_succ,Pi.smul_apply,smul_eq_mul,mul_add]

def fixedPath (F : Type) [Field F] (t : T) : Submodule F (Port T l → F) where
  carrier := {z | Law w t z}
  zero_mem' := by
    have h (k : Fin (l+1)) (a : T) : arrive w (0 : Port T l → F) k a = 0 := by
      cases k using Fin.cases <;> simp [arrive_zero,arrive_succ]
    exact ⟨fun _ _ => (h _ _).trans (zero_add 0).symm,fun _ _ => h _ _⟩
  add_mem' := by
    rintro v z ⟨hv,ev⟩ ⟨hz,ez⟩
    constructor
    · intro j a
      simp only [add_in,hv,hz,Pi.add_apply]
      ring
    intro a ha
    rw [add_in,ev a ha,ez a ha,zero_add]
  smul_mem' := by
    rintro c z ⟨hz,ez⟩
    constructor
    · intro j a
      simp only [scale_in,hz,Pi.smul_apply,smul_eq_mul,mul_add]
    intro a ha
    rw [scale_in,ez a ha,mul_zero]

abbrev Address (T : Type) (l n : ℕ) := Fin n × Port T l
abbrev Expanded (F T : Type) (l n : ℕ) := Matrix (Address T l n) (Address T l n) F

def root (i : Fin n) : Address T l n := (i,none)
def core (Y : Expanded F T l n) : Square F n := Y.submatrix root root
def track (Y : Expanded F T l n) (i j : Fin n) (p : Port T l) := Y (root i) (j,p)

def ambient (L : Submodule F (Square F n)) (W : Fin n → Fin l → T) (t : Fin n → T) :
    Submodule F (Expanded F T l n) where
  carrier := {Y | core Y ∈ L ∧ (∀ i j, track Y i j ∈ fixedPath (W j) F (t j)) ∧
    ∀ r v, Y r v = Y (root r.1) v}
  zero_mem' := ⟨L.zero_mem,fun _ _ => Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    rintro Y Z ⟨hY,hv,h⟩ ⟨hZ,hz,g⟩
    refine ⟨L.add_mem hY hZ,fun i j => (fixedPath (W j) F (t j)).add_mem (hv i j) (hz i j),?_⟩
    intro r v
    rw [Matrix.add_apply,Matrix.add_apply,h r v,g r v]
  smul_mem' := by
    rintro c Y ⟨hY,hv,h⟩
    refine ⟨L.smul_mem c hY,fun i j => (fixedPath (W j) F (t j)).smul_mem c (hv i j),?_⟩
    intro r v
    rw [Matrix.smul_apply,Matrix.smul_apply,h r v]

end Outer.Routing
#print axioms Outer.Routing.fixedPath
#print axioms Outer.Routing.ambient
