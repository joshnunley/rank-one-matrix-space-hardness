import DyadicBasis
open AxisFit DistanceRank Outer.Penalty
namespace Outer.Input
variable {s : ℕ}

abbrev Literal (s : ℕ) := Fin s × Bool

/-- Clause lists include repeated literals, repeated clauses and empty clauses. -/
inductive Clause (s : ℕ) where
  | empty
  | one (x : Literal s)
  | two (x y : Literal s)
  | three (x y z : Literal s)

def holds (x : Fin s → Bool) (l : Literal s) := x l.1 = l.2

def valid (x : Fin s → Bool) : Clause s → Prop
  | .empty => False
  | .one l => holds x l
  | .two l r => holds x l ∨ holds x r
  | .three l r t => holds x l ∨ holds x r ∨ holds x t

def solution (C : List (Clause s)) := ∃ x, ∀ c ∈ C, valid x c

def fresh (s : ℕ) (b : Bool) : Bit (s+1) := (0,0,0,b,b,b)

def triple (x y z : Literal s) : Bit (s+1) :=
  (x.1.succ,y.1.succ,z.1.succ,x.2,y.2,z.2)

def expand : Clause s → List (Bit (s+1))
  | .empty => [fresh s true,fresh s false]
  | .one x => [triple x x x]
  | .two x y => [triple x y y]
  | .three x y z => [triple x y z]

def sat (x : Fin s → Bool) : Bit s → Prop
  | (i,j,k,u,v,w) => x i = u ∨ x j = v ∨ x k = w

theorem expand_iff (x : Fin (s+1) → Bool) (c : Clause s) :
    (∀ b ∈ expand c, sat x b) ↔ valid (fun i => x i.succ) c := by
  cases c with
  | empty => cases h : x 0 <;> simp [expand,fresh,sat,h,valid]
  | one => simp [expand,triple,sat,valid,holds]
  | two => simp [expand,triple,sat,valid,holds]
  | three => simp [expand,triple,sat,valid,holds]

def incidence (C : List (Clause s)) (b : Bit (s+1)) : Bool :=
  (C.flatMap expand).contains b

theorem length (C : List (Clause s)) : (C.flatMap expand).length ≤ 2*C.length := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have h : (expand c).length ≤ 2 := by cases c <;> simp [expand]
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem encoded (C : List (Clause s)) (x : Fin (s+1) → Bool) :
    Satisfies (formula (incidence C)) x ↔ ∀ c ∈ C, valid (fun i => x i.succ) c := by
  have he : Satisfies (formula (incidence C)) x ↔
      ∀ b ∈ C.flatMap expand, sat x b := by
    constructor
    · rintro h ⟨i,j,k,u,v,w⟩ hb
      exact h i j k u v w (by simpa [formula,incidence] using hb)
    intro h i j k u v w hb
    exact h (i,j,k,u,v,w) (by simpa [formula,incidence] using hb)
  rw [he]
  constructor
  · intro h c hc
    exact (expand_iff x c).mp fun b hb => h _ (List.mem_flatMap.mpr ⟨c,hc,hb⟩)
  intro h b hb
  obtain ⟨c,hc,hh⟩ := List.mem_flatMap.mp hb
  exact (expand_iff x c).mpr (h c hc) b hh

theorem equivalent (C : List (Clause s)) :
    (∃ x, Satisfies (formula (incidence C)) x) ↔ solution C := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(encoded C x).mp hx⟩
  rintro ⟨x,hx⟩
  refine ⟨Fin.cases false x,(encoded _ _).mpr ?_⟩
  simpa using hx

end Outer.Input
#print axioms Outer.Input.length
#print axioms Outer.Input.equivalent
