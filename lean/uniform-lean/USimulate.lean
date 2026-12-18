import UJoin
namespace HardRank.Stack

variable {d : ℕ}

def deeper (i : Fin d) : Fin d := if h : i.val+1 < d then ⟨i.val+1,h⟩ else i

def flatten : Code → Fin d → Machine d
  | .edit r a, i => .single i r a
  | .seq p q, i => .seq (flatten p i) (flatten q i)
  | .test r f p q, i => .test i r f (flatten p i) (flatten q i)
  | .loop r f p, i => .loop i r f (flatten p i)
  | .call p, i => flatten p (deeper i)

theorem Memory.test (s : Store) (i : Fin d) (env : Fin d → Bank) (r : Reg) (f : Flag) :
    (Memory.frame i s env).bit i r f = peek f (s.get r) := by rw [Memory.bit,Memory.active]

theorem flatten_ok {p : Code} {s t : Store} {n : ℕ} (h : Runs p s t n)
    (i : Fin d) (env : Fin d → Bank) (hd : i.val + p.depth < d) :
    (flatten p i).Done (Memory.frame i s env) (Memory.frame i t env) n := by
  induction h generalizing i env with
  | @edit s r op =>
    have h := Machine.atom (i:=i) (r:=r) (v:=Memory.frame i s env) op
    rw [Memory.edit,Memory.active,Memory.replace] at h
    exact h
  | seq _ _ ha hb =>
    rw [Code.depth] at hd
    exact Machine.chain (ha i env (by omega)) (hb i env (by omega))
  | yes e _ ih =>
    rw [Code.depth] at hd
    rw [flatten]
    exact Machine.yes (by rw [Memory.test]; exact e) (ih i env (by omega))
  | no e _ ih =>
    rw [Code.depth] at hd
    rw [flatten]
    exact Machine.no (by rw [Memory.test]; exact e) (ih i env (by omega))
  | done e =>
    rw [flatten]
    exact Machine.exitLoop (by rw [Memory.test]; exact e)
  | step e _ _ ha hb =>
    rw [flatten]
    exact Machine.enterLoop (by rw [Memory.test]; exact e) (ha i env hd) (hb i env hd)
  | @call p x y b c d' e n _ ih =>
    rw [Code.depth] at hd
    have he : (deeper i).val = i.val+1 := by rw [deeper,dif_pos (show i.val+1 < d by omega)]
    let B := Bank.mk b c d' e
    have hh := ih (deeper i) (fun k => if k = i then B else env k) (by omega)
    rw [Memory.fresh i _ he B x env,Memory.fresh i _ he B y env] at hh
    exact hh
  | le _ e ih => exact Machine.Path.le (ih i env hd) e

def banks (p : Prog) := (translate p).depth + 1
def machine (p : Prog) : Machine (banks p) :=
  flatten (translate p) ⟨0,Nat.succ_pos _⟩

theorem simulate (p : Prog) (x : V) {n : ℕ} (h : 100*(p.run x).2 ≤ n) :
    (machine p).tick^[n] (some (machine p).entry,Memory.initial (banks p) x.bits) =
      (none,Memory.initial (banks p) (p.run x).1.bits) := by
  let : NeZero (banks p) := ⟨Nat.succ_ne_zero _⟩
  have ht := flatten_ok (translated p x) (0 : Fin (banks p)) (fun _ => empty)
    (by simp [banks])
  rw [Memory.start,Memory.start] at ht
  exact Machine.stopped _ ht h

end HardRank.Stack

#print axioms HardRank.Stack.flatten_ok
#print axioms HardRank.Stack.simulate
