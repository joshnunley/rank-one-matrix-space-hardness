import UFlat
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section

open Polynomial Finset
variable {T I : Type} [Field T] {b h : ℕ} (E : Address T I b)

def evaluate (h : ℕ) (x : Cube T (3*b)) (t : T) :=
  (evalRingHom t).comp (specialize h x)

def readCell (c : Cell b h) : Outer.Array T b h →ₗ[T] T where
  toFun a := atCell a c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def four (h : ℕ) (x : Cube T (3*b)) (jt : Eqn × T) :
    Outer.Array T b h →ₗ[T] Tag T :=
  let p (i : RowId b) := valAt (B:=Outer.degree b) (w:=digitsWidth b h) jt.2 i
  let q := ∑ i, evaluate h x jt.2 (vanish E.box i) • p (aux (3*b) jt.1 i)
  LinearMap.pi ![p (copy _ 0),p (copy _ 1),p (copy _ 2),q]

def measure (h : ℕ) (s : Site T (3*b)) : Check T b h → Outer.Array T b h →ₗ[T] Tag T
  | .inl c => LinearMap.pi fun _ => readCell c
  | .inr jt => four E h s.val.2 jt

variable [Fintype I] (C : ClauseSet I)

def acceptPoint (h : ℕ) (x : Cube T (3*b)) (jt : Eqn × T) (z : Tag T) : Prop :=
  E.expression C (evaluate h x jt.2) jt.1 (fun i => z i.castSucc) - z 3 = 0

def accept (h : ℕ) (s : Site T (3*b)) : Check T b h → Tag T → Prop
  | .inl c => fun z => blank E s c → z 0 = 0
  | .inr jt => fun z => s.val.1 = none → acceptPoint E C h s.val.2 jt z

omit [Fintype I] in
theorem fourth (x : Cube T (3*b)) (jt : Eqn × T) (a : Outer.Array T b h) :
    four E h x jt a 3 = ∑ i, evaluate h x jt.2 (vanish E.box i) *
      evalRingHom jt.2 (pointValue a (aux _ jt.1 i)) := by
  change (∑ i, evaluate h x jt.2 (vanish E.box i) •
    valAt (B:=Outer.degree b) (w:=digitsWidth b h) jt.2 (aux (3*b) jt.1 i)) a = _
  rw [LinearMap.sum_apply]; rfl

theorem four_ok (x : Cube T (3*b)) (jt : Eqn × T) (a : Outer.Array T b h) :
    acceptPoint E C h x jt (four E h x jt a) ↔ E.testValue C h x jt a := by
  have hc : (fun i : Fin 3 => four E h x jt a i.castSucc) =
      (evalRingHom jt.2 ∘ pointValue a) ∘ copy (3*b) := by
    funext i; fin_cases i <;> rfl
  rw [acceptPoint,Address.testValue,E.map_check,Address.check,hc,fourth]
  rfl

theorem points [Fintype T] (hp : 4*digitsWidth b h < Fintype.card T)
    (x : Cube T (3*b)) (a : Outer.Array T b h) :
    (∀ jt, acceptPoint E C h x jt (four E h x jt a)) ↔ E.pointPass C h x a := by
  simp only [four_ok]
  constructor
  · intro ha j
    apply eq_of_degrees_lt_of_eval_finset_eq (univ : Finset T)
    · rw [card_univ]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        ((E.check_degree C h x (Nat.succ_pos _) (Nat.le_succ _) a j).trans_lt hp))
    · simp
    intro t _
    rw [eval_zero]
    exact ha (j,t)
  · intro ha j; rw [Address.testValue,ha j.1,map_zero]

theorem exact_tests [Fintype T] (hh : 0 < h) (hi : Outer.degree b+1 ≤ Fintype.card T)
    (hp : 4*digitsWidth b h < Fintype.card T) (s : Site T (3*b)) (a : Outer.Array T b h) :
    (∀ p, accept E C h s p (measure E h s p a)) ↔ (E.system C h hp).checks.allowed s a := by
  rw [(E.system C h hp).passing]
  change _ ↔ E.rules C h s a
  rw [← blanks E C hh hi,← points E C hp]
  constructor
  · intro h; exact ⟨fun c => h (.inl c),fun hs jt => h (.inr jt) hs⟩
  · rintro ⟨hc,hp⟩ (c|jt)
    · exact hc c
    · exact fun hs => hp hs jt

end
end HardRank.Start

#print axioms HardRank.Start.exact_tests
