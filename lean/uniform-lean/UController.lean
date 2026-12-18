import UStacks
namespace HardRank.Stack

/-- Instruction operands are literal finite addresses. Each instruction
    edits one stack, or branches on one test of the top of one stack. -/
inductive Inst (d : ℕ) (L : Type)
  | edit (i : Fin d) (r : Reg) (a : Op) (next : L)
  | test (i : Fin d) (r : Reg) (f : Flag) (yes no : L)

variable {d : ℕ}

def Inst.map {L T : Type} (g : L → T) : Inst d L → Inst d T
  | .edit i r a k => .edit i r a (g k)
  | .test i r f p q => .test i r f (g p) (g q)

def Inst.run {L : Type} (v : Memory d) : Inst d L → L × Memory d
  | .edit i r a k => (k,v.edit i r a)
  | .test i r f p q => (if v.bit i r f then p else q,v)

theorem Inst.mapped {L T : Type} (g : L → T) (v : Memory d) (a : Inst d L) :
    (a.map g).run v = (g (a.run v).1,(a.run v).2) := by
  cases a with
  | edit => rfl
  | test => simp only [map,run]; split <;> rfl

structure Machine (d : ℕ) where
  Label : Type
  [finite : Finite Label]
  entry : Label
  code : Label → Inst d (Option Label)

attribute [instance] Machine.finite

namespace Machine
variable (M : Machine d)

def next (l : M.Label) (v : Memory d) := (M.code l).run v

/-- Once halted the output stays fixed. -/
def tick : Option M.Label × Memory d → Option M.Label × Memory d
  | (none,v) => (none,v)
  | (some l,v) => M.next l v

inductive Path : Option M.Label → Memory d → Option M.Label → Memory d → ℕ → Prop
  | refl {s v} : Path s v s v 0
  | step {l v s w t u n} : M.next l v = (s,w) →
    Path s w t u n → Path (.some l) v t u (n+1)
  | le {s v t u n m} : Path s v t u n → n ≤ m → Path s v t u m

def Done (x y : Memory d) (n : ℕ) := M.Path (some M.entry) x none y n

namespace Path
variable {M} {s t k : Option M.Label} {v w u : Memory d} {n m : ℕ}

theorem trans (p : M.Path s v t w n) (q : M.Path t w k u m) : M.Path s v k u (n+m) := by
  induction p with
  | refl => exact q.le (by omega)
  | step e _ ih => exact (Path.step e (ih q)).le (by omega)
  | le _ h ih => exact (ih q).le (by omega)

theorem finish (h : M.Path s v t w n) (he : t = none) (ht : n ≤ m) :
    M.tick^[m] (s,v) = (none,w) := by
  induction h generalizing m with
  | refl =>
    subst_vars
    exact Function.iterate_fixed (f:=M.tick) (x:=(none,_)) rfl m
  | @step l v s w t u n e _ ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply,show M.tick (some l,v) = (s,w) from e]
      exact ih he (by omega)
  | le _ h ih => exact ih he (by omega)

end Path

theorem stopped {v w : Memory d} {n m : ℕ} (h : M.Done v w n) (ht : n ≤ m) :
    M.tick^[m] (some M.entry,v) = (none,w) := h.finish rfl ht

def link {L R : Type} (f : L → R) (stop : Option R) : Option L → Option R
  | some l => some (f l)
  | none => stop

theorem Path.map {M N : Machine d} (f : M.Label → N.Label) (exit : Option N.Label)
    (ok : ∀ l, N.code (f l) = (M.code l).map (link f exit))
    {s t v w n} (h : M.Path s v t w n) :
    N.Path (link f exit s) v (link f exit t) w n := by
  induction h with
  | refl => exact .refl
  | @step l v s w t u n e _ ih =>
    change N.Path (some (f l)) v _ _ _
    refine Path.step ?_ ih
    change (N.code (f l)).run v = _
    rw [ok,Inst.mapped]
    unfold next at e
    rw [e]
  | le _ h ih => exact ih.le h

end Machine
end HardRank.Stack

#print axioms HardRank.Stack.Machine.Path.map
#print axioms HardRank.Stack.Machine.stopped
