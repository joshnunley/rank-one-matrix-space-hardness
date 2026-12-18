import LinearPaths
open Finset Matrix AxisFit DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Routing
variable {T F I : Type} [Field T] [Field F] {l n m : ℕ}

variable (W : Fin n → Fin l → T) (x : Fin n → Fin l → Bool)

def extend (M : Square F n) : Expanded F T l n :=
  Matrix.of fun i j => send (W j.1) (x j.1) (M i.1 j.1) j.2

theorem core_extend (M : Square F n) : core (extend W x M) = M := by
  ext i j
  simp [core,root,extend,send,onPath]

theorem extend_zero : extend W x (0 : Square F n) = 0 := by
  ext i j
  simp [extend,send]

def Admit (L : Submodule F (Square F n)) (t : Fin n → T) (Y : Expanded F T l n) :=
  Y ∈ ambient L W t ∧ ∀ v, ¬active (x v.1) v.2 → ∀ i, Y i v = 0

variable {L : Submodule F (Square F n)} {t : Fin n → T}

theorem construct {M : Square F n}
    (hm : M ∈ columns L (fun j => total (W j) (x j) (Fin.last l) = t j)) :
    Admit W x L t (extend W x M) := by
  have h (i j : Fin n) := pass (W j) (x j) (t:=t j) (M i j) (fun hn => hm.2 j hn i)
  refine ⟨⟨?_,fun i j => (h i j).1,fun _ _ => rfl⟩,?_⟩
  · rw [core_extend]
    exact hm.1
  intro v hv i
  exact (h i.1 v.1).2 v.2 hv

theorem restrict_back {Y : Expanded F T l n} (hy : Admit W x L t Y) :
    core Y ∈ columns L (fun j => total (W j) (x j) (Fin.last l) = t j) ∧
    Y = extend W x (core Y) := by
  have ho (i j : Fin n) : Off (x j) (track Y i j) :=
    fun v hv => hy.2 (j,v) hv (root i)
  have h (i j : Fin n) := unique (W j) (x j) (t:=t j) (z:=track Y i j)
    (hy.1.2.1 i j) (ho i j)
  refine ⟨⟨hy.1.1,fun j hj i => (h i j).1 hj⟩,?_⟩
  ext i j
  exact (hy.1.2.2 i j).trans (congrFun (h i.1 j.1).2 j.2)

theorem rank_part {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (M : Matrix A B F) (f : C → A) (g : D → B) : (M.submatrix f g).rank ≤ M.rank := by
  have h := (M.submatrix f (Equiv.refl B)).transpose.rank_submatrix_le g (Equiv.refl C)
  change (M.submatrix f g).transpose.rank ≤ (M.submatrix f (Equiv.refl B)).transpose.rank at h
  rw [Matrix.rank_transpose,Matrix.rank_transpose] at h
  exact h.trans (M.rank_submatrix_le f (Equiv.refl B))

variable [Fintype T]

theorem rank_exact (M : Square F n) : (extend W x M).rank = M.rank := by
  let π : Address T l n → Fin n := Prod.fst
  let d : Address T l n → F := fun v => if onPath (W v.1) (x v.1) v.2 then 1 else 0
  have h : extend W x M = M.submatrix π π * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp [extend,send,π,d]
  apply le_antisymm
  · rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (rank_part _ π π)
  have h1 : (core (extend W x M)).rank ≤ (extend W x M).rank := rank_part _ root root
  rwa [core_extend] at h1

end Outer.Routing
#print axioms Outer.Routing.construct
#print axioms Outer.Routing.restrict_back
#print axioms Outer.Routing.rank_exact
