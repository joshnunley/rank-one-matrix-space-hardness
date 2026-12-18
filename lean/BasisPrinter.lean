import ClauseList
open AxisFit DistanceRank Outer.Penalty Finset
namespace Outer.Input
variable {s m w : ℕ}

/-- The second component counts comparisons of two signed triples. -/
def scan (i : Bit s) : List (Bit s) → Bool × ℕ
  | [] => (false,0)
  | b :: bs => if i == b then (true,1) else
      let r := scan i bs
      (r.1, r.2+1)

theorem scan_spec (i : Bit s) (bs : List (Bit s)) :
    (scan i bs).1 = bs.contains i ∧ (scan i bs).2 ≤ bs.length := by
  induction bs with
  | nil => simp [scan]
  | cons b bs ih =>
    by_cases h : i = b
    · subst b; simp [scan]
    have hi : (i == b) = false := by simpa
    rw [scan,if_neg (by simp [hi])]
    exact ⟨by simpa [List.contains_cons,h,Ne.symm h] using ih.1,Nat.succ_le_succ ih.2⟩

def emit (B : List (Bit s)) : Wire s → Bool × ℕ
  | .const b => (b,0)
  | .input i p =>
    let r := scan i B
    (if r.1 then p else !p,r.2)

theorem emit_spec (C : List (Clause s)) (v : Wire (s+1)) :
    (emit (C.flatMap expand) v).1 = Wire.read (incidence C) v ∧
    (emit (C.flatMap expand) v).2 ≤ 2*C.length := by
  cases v with
  | const b => exact ⟨rfl,Nat.zero_le _⟩
  | input i p =>
    obtain ⟨hr,hc⟩ := scan_spec i (C.flatMap expand)
    exact ⟨by simp only [emit,Wire.read,incidence,hr]
              split <;> simp_all,hc.trans (length C)⟩

def comparisons (C : List (Clause s)) (W : Index m w → Wire (s+1)) : ℕ :=
  ∑ k, (emit (C.flatMap expand) (W k)).2

theorem cost (C : List (Clause s)) (W : Index m w → Wire (s+1)) :
    comparisons C W ≤ Fintype.card (Index m w) * (2*C.length) := by
  unfold comparisons
  calc
    _ ≤ ∑ _k : Index m w, 2*C.length := sum_le_sum fun k _ => (emit_spec C (W k)).2
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

/-- On a list of clauses, a fixed advice array of polynomial size
suffices. Its construction time is outside the comparison count. -/
theorem printer {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ j : ℕ, s+1 ≤ 2^j ∧ 3*2^j ≤ (K+s)^d ∧
    ∀ (F : Type) [Field F] [Finite F] (w : ℕ) (enc : F ↪ (Fin w → Bool)),
      Fintype.card (Index (2^j) w) ≤ w*(K+s)^(4*d) ∧
      ∃ W : Index (2^j) w → Wire (s+1), ∀ C : List (Clause s),
        comparisons C W ≤ w*(K+s)^(4*d)*(2*C.length) ∧
        ∃ B : Fin (2^j) × Fin (2^j) → Square F (3*2^j),
          (∀ k, (emit (C.flatMap expand) (W k)).1 = signal enc B k) ∧ LinearIndependent F B ∧
          Separates (Submodule.span F (Set.range B)) ε (solution C) := by
  obtain ⟨K,d,h⟩ := dyadic_bits he hu
  refine ⟨K+1,d,?_⟩
  intro s
  obtain ⟨j,hs,hm,hj⟩ := h (s+1)
  rw [show K+1+s = K+(s+1) by omega]
  refine ⟨j,hs,hm,?_⟩
  intro F f hf w enc
  obtain ⟨hb,W,hW⟩ := hj F w enc
  refine ⟨hb,W,?_⟩
  intro C
  obtain ⟨B,hB,hI,hS⟩ := hW (incidence C)
  rw [equivalent] at hS
  exact ⟨(cost C W).trans (Nat.mul_le_mul_right _ hb),B,
    fun k => (emit_spec C (W k)).1.trans (hB k),hI,hS⟩

end Outer.Input
#print axioms Outer.Input.scan_spec
#print axioms Outer.Input.cost
#print axioms Outer.Input.printer
