import UCompile

/- Memory for the actual finite controller. The stack with the input
   is shared. Each of d banks contributes four further binary stacks. -/
namespace HardRank.Stack

structure Bank where
  b : Word
  c : Word
  d : Word
  e : Word

def empty : Bank := ⟨[],[],[],[]⟩
def Store.bank (s : Store) : Bank := ⟨s.b,s.c,s.d,s.e⟩
def Bank.put (b : Bank) (x : Word) : Store := ⟨x,b.b,b.c,b.d,b.e⟩

structure Memory (d : ℕ) where
  main : Word
  banks : Fin d → Bank

namespace Memory
variable {d : ℕ} (v : Memory d) (i : Fin d)

def initial (d : ℕ) (x : Word) : Memory d := ⟨x,fun _ => empty⟩

def view := (v.banks i).put v.main

def set (s : Store) : Memory d :=
  ⟨s.a,fun j => if j = i then s.bank else v.banks j⟩

/-- A write changes just one stack. The instruction has no access to
    the rest of any stack when it chooses a new bit. -/
def edit (r : Reg) (a : Op) : Memory d := v.set i ((v.view i).change a.edit r)

def bit (r : Reg) (f : Flag) := peek f ((v.view i).get r)

def frame (i : Fin d) (s : Store) (env : Fin d → Bank) : Memory d :=
  ⟨s.a,fun j => if j = i then s.bank else if j < i then env j else empty⟩

theorem active (s : Store) (env : Fin d → Bank) : (frame i s env).view i = s := by
  simp [view,frame,Store.bank,Bank.put]

theorem replace (s t : Store) (env : Fin d → Bank) :
    (frame i s env).set i t = frame i t env := by
  unfold set frame
  congr 1
  funext j; split <;> simp_all

theorem fresh (j : Fin d) (e : j.val = i.val+1) (b : Bank) (x : Word) (env : Fin d → Bank) :
    frame j (clean x) (fun k => if k = i then b else env k) = frame i (b.put x) env := by
  unfold frame
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    rw [if_neg (show i ≠ j by omega),if_pos (show i < j by omega),if_pos rfl]
    simp only [if_true]; rfl
  rw [if_neg hk]
  by_cases he : k = j
  · subst k
    simp only [if_true,if_neg (show ¬j < i by omega)]; rfl
  rw [if_neg he]
  by_cases h : k < i
  · rw [if_pos h,if_pos (show k < j by omega)]
    simp only [if_neg hk]
  rw [if_neg h,if_neg (show ¬k < j by omega)]

theorem start {d : ℕ} [NeZero d] (x : Word) :
    frame (0 : Fin d) (clean x) (fun _ => empty) = initial d x := by
  unfold frame initial
  congr 1
  funext j
  split <;> simp [clean,Store.bank,empty]

end Memory

def Code.depth : Code → ℕ
  | .edit .. => 0
  | .seq p q | .test _ _ p q => max p.depth q.depth
  | .loop _ _ p => p.depth
  | .call p => p.depth + 1

end HardRank.Stack

#print axioms HardRank.Stack.Memory.fresh
