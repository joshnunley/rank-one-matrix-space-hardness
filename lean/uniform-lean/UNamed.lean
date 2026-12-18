import UOriginal
import ClauseList

/- Clause lists with arbitrary finite bit strings as identifiers. Each row
   is empty or has three slots. Shorter nonempty rows can repeat literals.
   Each literal gets a distinct variable. Matching names give implications
   in both directions, without interpreting any name as a numeric bound. -/
namespace HardRank
open Outer.Penalty
open scoped Classical
noncomputable section

structure Named where
  m : ℕ
  active : Fin m → Bool
  name : Fin (m*3) → List Bool
  sign : Fin (m*3) → Bool

namespace Named
variable (C : Named)
def atPos (i : Fin C.m) (j : Fin 3) := finProdFinEquiv (i,j)
def trueAt (x : List Bool → Bool) (i : Fin C.m) (j : Fin 3) :=
  x (C.name (C.atPos i j)) = C.sign (C.atPos i j)

def sat : Prop := ∃ x : List Bool → Bool, ∀ i, C.active i = true ∧
  (C.trueAt x i 0 ∨ C.trueAt x i 1 ∨ C.trueAt x i 2)

def row (i : Fin C.m) : Bit (C.m*3+1) :=
  ((C.atPos i 0).succ,(C.atPos i 1).succ,(C.atPos i 2).succ,
    C.sign (C.atPos i 0),C.sign (C.atPos i 1),C.sign (C.atPos i 2))

def same (i j : Fin (C.m*3)) : Bit (C.m*3+1) :=
  (i.succ,j.succ,j.succ,false,true,true)

def occurs (k : Bit (C.m*3+1)) :=
  (∃ i, k = C.row i) ∨
  ((∃ i, C.active i = false) ∧
    (k = Outer.Input.fresh (C.m*3) false ∨ k = Outer.Input.fresh (C.m*3) true)) ∨
  (∃ i j, C.name i = C.name j ∧ k = C.same i j)

def instanceOf : Instance := ⟨C.m*3+1,fun k => decide (C.occurs k)⟩

theorem satisfies (f : Fin (C.m*3+1) → Bool) :
    (∀ k, C.occurs k → Outer.Input.sat f k) ↔
      (∀ i, Outer.Input.sat f (C.row i)) ∧ (∀ i, C.active i = true) ∧
      (∀ i j, C.name i = C.name j → f i.succ = f j.succ) := by
  constructor
  · intro h
    refine ⟨fun i => h _ (.inl ⟨i,rfl⟩),?_,?_⟩
    · intro i
      by_contra hn
      have he : ∃ j, C.active j = false := ⟨i,Bool.eq_false_iff.mpr hn⟩
      have h0 := h _ (.inr (.inl ⟨he,.inl rfl⟩))
      have h1 := h _ (.inr (.inl ⟨he,.inr rfl⟩))
      simp [Outer.Input.fresh,Outer.Input.sat] at h0 h1
      exact Bool.false_ne_true (h0.symm.trans h1)
    intro i j he
    have h1 := h _ (.inr (.inr ⟨i,j,he,rfl⟩))
    have h2 := h _ (.inr (.inr ⟨j,i,he.symm,rfl⟩))
    cases hi : f i.succ <;> cases hj : f j.succ <;>
      simp_all only [same,Outer.Input.sat,Bool.false_eq_true,Bool.true_eq_false,or_self]
  rintro ⟨h,h',h''⟩ _ (⟨i,rfl⟩|⟨⟨i,hi⟩,_⟩|⟨i,j,he,rfl⟩)
  · exact h i
  · exact (Bool.false_ne_true (hi.symm.trans (h' i))).elim
  · simp only [same,Outer.Input.sat,h'' i j he]
    cases f j.succ <;> simp

theorem equivalent : Sat C.instanceOf ↔ C.sat := by
  have he : Sat C.instanceOf ↔ ∃ f, ∀ k, C.occurs k → Outer.Input.sat f k := by
    constructor
    · rintro ⟨f,hf⟩
      refine ⟨f,?_⟩
      rintro ⟨i,j,k,s,t,u⟩ hk
      exact hf i j k s t u (decide_eq_true hk)
    rintro ⟨f,hf⟩
    exact ⟨f,fun i j k s t u hk => hf (i,j,k,s,t,u) (of_decide_eq_true hk)⟩
  rw [he]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨h1,h2,h3⟩ := (C.satisfies f).mp h
    let g := fun w => decide (∃ i, C.name i = w ∧ f i.succ = true)
    have hg (i : Fin (C.m*3)) : g (C.name i) = f i.succ := by
      apply Bool.eq_iff_iff.mpr
      unfold g; rw [decide_eq_true_iff]
      exact ⟨fun ⟨j,hj,hf⟩ => (h3 i j hj.symm).trans hf,fun hi => ⟨i,rfl,hi⟩⟩
    refine ⟨g,fun i => ⟨h2 i,?_⟩⟩
    simp only [trueAt,hg]
    exact h1 i
  · rintro ⟨g,h⟩
    let f : Fin (C.m*3+1) → Bool := Fin.cases false (fun i => g (C.name i))
    refine ⟨f,(C.satisfies f).mpr ⟨?_,fun i => (h i).1,?_⟩⟩
    · intro i
      simpa only [row,Outer.Input.sat,f,Fin.cases_succ,trueAt] using (h i).2
    · intro i j h
      simp [f,h]

end Named
end
end HardRank
#print axioms HardRank.Named.equivalent
