import UListGap

/- Structured assembly. Each block has five binary stacks. A statically
   nested subprogram shares the first stack and has its own four initially
   empty stacks. A successful return must also leave those four empty.
   Static allocation and elimination of subprograms are proved separately. -/
namespace HardRank.Stack

abbrev Word := List Bool

inductive Reg | a | b | c | d | e
deriving DecidableEq, Repr

structure Store where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
deriving DecidableEq, Repr

def clean (x : Word) : Store := ⟨x,[],[],[],[]⟩

def Store.get (s : Store) : Reg → Word
  | .a => s.a
  | .b => s.b
  | .c => s.c
  | .d => s.d
  | .e => s.e

def Store.change (s : Store) (f : Word → Word) : Reg → Store
  | .a => { s with a := f s.a }
  | .b => { s with b := f s.b }
  | .c => { s with c := f s.c }
  | .d => { s with d := f s.d }
  | .e => { s with e := f s.e }

inductive Flag | full | one

def peek : Flag → Word → Bool
  | .full, [] => false
  | .full, _ :: _ => true
  | .one, [] => false
  | .one, b :: _ => b

inductive Op | pop | push (b : Bool)

def Op.edit : Op → Word → Word
  | .pop => List.tail
  | .push b => List.cons b

inductive Code
  | edit (r : Reg) (op : Op)
  | seq (p q : Code)
  | test (r : Reg) (f : Flag) (p q : Code)
  | loop (r : Reg) (f : Flag) (body : Code)
  | call (p : Code)

def push (r : Reg) (b : Bool) := Code.edit r (.push b)
def pop (r : Reg) := Code.edit r .pop

infixr:65 " ;;ₛ " => Code.seq

/-- A run in at most the indicated number of single-stack operations.
    Loops pay a test even when taking no iterations. -/
inductive Runs : Code → Store → Store → ℕ → Prop
  | edit {s : Store} (r : Reg) (op : Op) :
    Runs (.edit r op) s (s.change op.edit r) 1
  | seq {p q : Code} {s t u : Store} {n m : ℕ} :
    Runs p s t n → Runs q t u m → Runs (.seq p q) s u (n+m)
  | yes {r : Reg} {f : Flag} {p q : Code} {s t : Store} {n : ℕ} :
    peek f (s.get r) = true → Runs p s t n → Runs (.test r f p q) s t (n+1)
  | no {r : Reg} {f : Flag} {p q : Code} {s t : Store} {n : ℕ} :
    peek f (s.get r) = false → Runs q s t n → Runs (.test r f p q) s t (n+1)
  | done {r : Reg} {f : Flag} {p : Code} {s : Store} :
    peek f (s.get r) = false → Runs (.loop r f p) s s 1
  | step {r : Reg} {f : Flag} {p : Code} {s t u : Store} {n m : ℕ} :
    peek f (s.get r) = true → Runs p s t n → Runs (.loop r f p) t u m →
    Runs (.loop r f p) s u (n+m+1)
  | call {p : Code} {x y b c d e : Word} {n : ℕ} :
    Runs p (clean x) (clean y) n → Runs (.call p) ⟨x,b,c,d,e⟩ ⟨y,b,c,d,e⟩ n
  | le {p : Code} {s t : Store} {n m : ℕ} :
    Runs p s t n → n ≤ m → Runs p s t m

/-- A segment of loop iterations, before taking the exit test. -/
structure Segment (r : Reg) (f : Flag) (body : Code) (s t : Store) (n : ℕ) : Prop where
  run : ∀ {u : Store} {m : ℕ}, Runs (.loop r f body) t u m → Runs (.loop r f body) s u (n+m)

namespace Segment
variable {r : Reg} {f : Flag} {p : Code} {s t u : Store} {m n : ℕ}

theorem refl : Segment r f p s s 0 :=
  ⟨fun h => h.le (by omega)⟩

theorem once (b : peek f (s.get r) = true) (h : Runs p s t n) :
    Segment r f p s t (n+1) := ⟨fun e => (Runs.step b h e).le (by omega)⟩

theorem trans (h : Segment r f p s t n) (k : Segment r f p t u m) :
    Segment r f p s u (n+m) := ⟨fun e => (h.run (k.run e)).le (by omega)⟩

theorem close (h : Segment r f p s t n) (e : peek f (t.get r) = false) :
    Runs (.loop r f p) s t (n+1) := h.run (.done e)

theorem le (h : Segment r f p s t n) (e : n ≤ m) :
    Segment r f p s t m := ⟨fun k => (h.run k).le (by omega)⟩

end Segment
end HardRank.Stack

#print axioms HardRank.Stack.Segment.trans
