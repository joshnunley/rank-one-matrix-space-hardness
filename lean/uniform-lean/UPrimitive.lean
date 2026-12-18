import UScan
namespace HardRank.Stack

def idle := push .a false ;;ₛ pop .a
theorem idles (s : Store) : Runs idle s s 2 := (Runs.edit .a (.push false)).seq (.edit .a .pop)

def digitsOf : ℕ → Code
  | 0 => push .a false
  | n+1 => digitsOf n ;;ₛ push .a true

def literal (n : ℕ) := clear .a ;;ₛ digitsOf n ;;ₛ push .a false

theorem wrote (n : ℕ) : Runs (digitsOf n) (clean []) (clean (unary n ++ [false])) (n+1) := by
  induction n with
  | zero => exact Runs.edit .a (.push false)
  | succ n ih => exact ih.seq (.edit .a (.push true))

theorem emitted (x : V) (n : ℕ) : Runs (literal n) (clean x.bits) (clean (V.num n).bits)
    (2*x.weight+n+3) := by
  have h := (clearA (a:=x.bits) (b:=[]) (c:=[]) (d:=[]) (e:=[])).seq
    ((wrote n).seq (.edit .a (.push false)))
  exact h.le (by simp; omega)

def left := Code.test .a .one (pop .a ;;ₛ scan ;;ₛ clear .a ;;ₛ move .c .a) (literal 0)
def right := Code.test .a .one (pop .a ;;ₛ scan ;;ₛ clear .c) (literal 0)

theorem left_ok (x : V) : Runs left (clean x.bits) (clean x.left.bits) (10*x.weight+10) := by
  cases x with
  | num n => exact (Runs.no (r:=.a) (f:=.one) rfl (emitted (.num n) 0)).le (by simp; omega)
  | pair y z =>
    have hm := moveCA (a:=[]) (b:=[]) (c:=y.bits.reverse) (d:=[]) (e:=[])
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hm
    have hs := (Runs.edit (s:=clean (V.pair y z).bits) .a .pop).seq
      ((scanned y z.bits).seq (clearA.seq hm))
    exact (Runs.yes (r:=.a) (f:=.one) rfl hs).le (by simp; omega)

theorem right_ok (x : V) : Runs right (clean x.bits) (clean x.right.bits) (10*x.weight+10) := by
  cases x with
  | num n => exact (Runs.no (r:=.a) (f:=.one) rfl (emitted (.num n) 0)).le (by simp; omega)
  | pair y z =>
    have hs := (Runs.edit (s:=clean (V.pair y z).bits) .a .pop).seq
      ((scanned y z.bits).seq clearC)
    exact (Runs.yes (r:=.a) (f:=.one) rfl hs).le (by simp; omega)

def shape := Code.test .a .one (literal 1) (literal 0)

theorem shape_ok (x : V) : Runs shape (clean x.bits) (clean (V.num x.tag).bits) (2*x.weight+5) := by
  cases x with
  | num n => exact (Runs.no (r:=.a) (f:=.one) rfl (emitted (.num n) 0)).le (by omega)
  | pair y z => exact (Runs.yes (r:=.a) (f:=.one) rfl (emitted (.pair y z) 1)).le (by omega)

def value := Code.test .a .one (literal 0) idle
def next := value ;;ₛ pop .a ;;ₛ push .a true ;;ₛ push .a false
def prev := value ;;ₛ pop .a ;;ₛ Code.test .a .one (pop .a) idle ;;ₛ push .a false

theorem value_ok (x : V) : Runs value (clean x.bits) (clean (V.num x.value).bits) (2*x.weight+4) := by
  cases x with
  | num n => exact (Runs.no (r:=.a) (f:=.one) rfl (idles (clean (V.num n).bits))).le (by omega)
  | pair y z => exact Runs.yes (r:=.a) (f:=.one) rfl (emitted (.pair y z) 0)

theorem next_ok (x : V) : Runs next (clean x.bits) (clean (V.num (x.value+1)).bits) (2*x.weight+7) :=
  (value_ok x).seq ((Runs.edit .a .pop).seq
    ((Runs.edit .a (.push true)).seq (Runs.edit .a (.push false))))

theorem prev_ok (x : V) : Runs prev (clean x.bits) (clean (V.num (x.value-1)).bits) (2*x.weight+9) := by
  have hs (n : ℕ) : Runs (pop .a ;;ₛ Code.test .a .one (pop .a) idle ;;ₛ push .a false)
      (clean (V.num n).bits) (clean (V.num (n-1)).bits) 5 := by
    cases n with
    | zero =>
      have h : Runs (Code.test .a .one (pop .a) idle) (clean [false]) (clean [false]) 3 :=
        .no rfl (idles _)
      exact (Runs.edit .a .pop (s:=clean (V.num 0).bits)).seq (h.seq (Runs.edit .a (.push false)))
    | succ n =>
      have h : Runs (Code.test .a .one (pop .a) idle) (clean (unary (n+1) ++ [false]))
          (clean (unary n ++ [false])) 2 := .yes rfl (Runs.edit .a .pop)
      exact ((Runs.edit .a .pop (s:=clean (V.num (n+1)).bits)).seq
        (h.seq (Runs.edit .a (.push false)))).le (by decide)
  exact (value_ok x).seq (hs _)

end HardRank.Stack

#print axioms HardRank.Stack.left_ok
#print axioms HardRank.Stack.prev_ok
