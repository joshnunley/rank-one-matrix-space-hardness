import Init

/- A fixed finite syntax for programs on bit-encoded trees. Unary leaves.
   No lookup primitives, arbitrary constants of function type, or external calls. -/
namespace HardRank

inductive V where
  | num (n : Nat)
  | pair (l r : V)
deriving DecidableEq, Repr

namespace V

def weight : V → Nat
  | .num n => n + 2
  | .pair x y => 1 + x.weight + y.weight

def bits : V → List Bool
  | .num n => false :: (List.replicate n true ++ [false])
  | .pair x y => true :: (x.bits ++ y.bits)

@[simp] theorem length_bits (x : V) : x.bits.length = x.weight := by
  induction x with
  | num n => simp [bits, weight]
  | pair x y h k => simp [bits, weight, h, k]; omega

theorem unary_cancel (i j : Nat) (u v : List Bool)
    (h : List.replicate i true ++ false :: u = List.replicate j true ++ false :: v) :
    i = j ∧ u = v := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at h
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih j h
      exact ⟨rfl,rfl⟩

/-- A single data item can be read without consuming any part of the next. -/
theorem cancel {x y : V} {u v : List Bool} (h : x.bits ++ u = y.bits ++ v) :
    x = y ∧ u = v := by
  induction x generalizing y u v with
  | num i =>
    cases y with
    | num j =>
      simp [bits] at h
      obtain ⟨rfl,rfl⟩ := unary_cancel i j u v h
      exact ⟨rfl,rfl⟩
    | pair a b => simp [bits] at h
  | pair x z hx hy =>
    cases y with
    | num j => simp [bits] at h
    | pair a b =>
      simp [bits] at h
      obtain ⟨rfl,h'⟩ := hx h
      obtain ⟨rfl,rfl⟩ := hy h'
      exact ⟨rfl,rfl⟩

theorem bits_injective {x y : V} (h : x.bits = y.bits) : x = y :=
  (cancel (u := []) (v := []) (by simpa using h : x.bits ++ [] = y.bits ++ [])).1

def value : V → Nat
  | .num n => n
  | .pair .. => 0

def left : V → V
  | .pair x _ => x
  | .num _ => .num 0

def right : V → V
  | .pair _ y => y
  | .num _ => .num 0

def tag : V → Nat
  | .num _ => 0
  | .pair .. => 1

@[simp] theorem weight_num (n : Nat) : (num n).weight = n+2 := rfl
@[simp] theorem weight_pair (x y : V) : (pair x y).weight = 1+x.weight+y.weight := rfl
@[simp] theorem value_num (n : Nat) : (num n).value = n := rfl
@[simp] theorem left_pair (x y : V) : (pair x y).left = x := rfl
@[simp] theorem right_pair (x y : V) : (pair x y).right = y := rfl

theorem value_le (x : V) : x.value ≤ x.weight := by
  cases x <;> simp [value, weight]

def list : List V → V
  | [] => .num 0
  | x :: xs => .pair x (list xs)

theorem list_inj {xs ys : List V} (h : list xs = list ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [list]
  | cons x xs ih =>
    cases ys <;> simp [list] at h
    obtain ⟨rfl,h⟩ := h
    rw [ih h]

def bit (b : Bool) : V := .num b.toNat

def word (bs : List Bool) : V := list (bs.map bit)

theorem word_inj {bs cs : List Bool} (h : word bs = word cs) : bs = cs := by
  have h' := list_inj h
  clear h
  induction bs generalizing cs with
  | nil => simpa using h'.symm
  | cons b bs ih =>
    cases cs with
    | nil => simp at h'
    | cons c cs =>
      simp only [List.map_cons, List.cons.injEq] at h'
      have t := ih h'.2
      have e : b = c := by
        have he := h'.1
        cases b <;> cases c <;> simp_all [bit]
      rw [e,t]

theorem word_size (bs : List Bool) :
    3*bs.length + 2 ≤ (word bs).weight ∧ (word bs).weight ≤ 4*bs.length + 2 := by
  induction bs with
  | nil => simp [word, list]
  | cons b bs ih =>
    change _ ≤ (pair (bit b) (word bs)).weight ∧ (pair (bit b) (word bs)).weight ≤ _
    cases b <;> simp [bit] <;> omega

end V

/-- Programs are first-order data. A loop runs a fixed body exactly as many
    times as its unary count. At step i the body sees ((input, i), state). -/
inductive Prog where
  | arg
  | lit (k : Nat)
  | first | second | shape | inc | dec
  | both (a b : Prog)
  | seq (a b : Prog)
  | branch (cond yes no : Prog)
  | loop (count start body : Prog)
deriving Repr

namespace Prog

abbrev Result := V × Nat

def emit (x y : V) : Result := (y, 1 + x.weight + y.weight)

def frame (x : V) (i : Nat) (a : V) := V.pair (.pair x (.num i)) a

/-- The body is the evaluator of a fixed subprogram. The iteration counter
    counts from zero. Charge for copying the frame and the body work. -/
def steps (body : V → Result) (x seed : V) : Nat → Result
  | 0 => (seed,seed.weight + 1)
  | n+1 =>
    let a := steps body x seed n
    let t := frame x n a.1
    let y := body t
    (y.1, a.2 + t.weight + y.2 + 1)

/-- Charge input and output bits to a primitive. Combinators also pay
    for the subcomputations actually executed. -/
def run : Prog → V → Result
  | .arg, x => emit x x
  | .lit k, x => emit x (.num k)
  | .first, x => emit x x.left
  | .second, x => emit x x.right
  | .shape, x => emit x (.num x.tag)
  | .inc, x => emit x (.num (x.value+1))
  | .dec, x => emit x (.num (x.value-1))
  | .both a b, x =>
    let u := a.run x
    let v := b.run x
    let z := V.pair u.1 v.1
    (z, u.2 + v.2 + z.weight + 1)
  | .seq a b, x =>
    let u := a.run x
    let v := b.run u.1
    (v.1, u.2 + v.2 + 1)
  | .branch c a b, x =>
    let q := c.run x
    let v := if q.1.value = 0 then a.run x else b.run x
    (v.1, q.2 + q.1.weight + v.2 + 1)
  | .loop c a b, x =>
    let q := c.run x
    let u := a.run x
    let v := steps b.run x u.1 q.1.value
    (v.1, q.2 + q.1.weight + u.2 + v.2 + 1)

theorem output_le (p : Prog) (x : V) : (p.run x).1.weight ≤ (p.run x).2 := by
  induction p generalizing x with
  | arg | lit | first | second | shape | inc | dec => simp [run, emit]
  | both a b ha hb => simp only [run]; omega
  | seq a b ha hb =>
    simp only [run]
    have := hb (a.run x).1
    omega
  | branch c a b hc ha hb =>
    simp only [run]
    specialize ha x
    specialize hb x
    split <;> omega
  | loop c a b hc ha hb =>
    have step : ∀ n, (steps b.run x (a.run x).1 n).1.weight ≤ (steps b.run x (a.run x).1 n).2 := by
      intro n
      cases n with
      | zero => simp [steps]
      | succ n =>
        rw [steps]
        have := hb (frame x n (steps b.run x (a.run x).1 n).1)
        dsimp only
        omega
    simp only [run]
    have := step (c.run x).1.value
    omega

end Prog
end HardRank
#print axioms HardRank.V.bits_injective
#print axioms HardRank.V.word_inj
#print axioms HardRank.Prog.output_le
