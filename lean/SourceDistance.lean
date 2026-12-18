import CircuitClean
open AxisFit Shortening TableCode DistanceRank
open scoped Classical
noncomputable section
namespace Transport

/-- The source field-size choice covers the tensor fitting threshold. -/
theorem fitting_size {b p : ℕ} (hb : 3 ≤ b) (hp : b^48 < p) :
    128*(3*b)*(2*b+1)^2 ≤ p := by
  have h1 : 2*b+1 ≤ 3*b := by omega
  have h2 : 3456 ≤ b^45 := by
    exact le_trans (show 3456 ≤ 3^45 by norm_num) (Nat.pow_le_pow_left hb _)
  calc
    _ ≤ 128*(3*b)*(3*b)^2 := by gcongr
    _ = 3456*b^3 := by ring
    _ ≤ b^45*b^3 := Nat.mul_le_mul_right _ h2
    _ = b^48 := by ring
    _ ≤ p := hp.le

/-- Finite Hamming-distance consequence with explicit numerical
conditions and a remaining extraction task on *clean* tables. The
field F carries the code. K carries the fitted polynomials. -/
theorem source_distance (F : Type) [Field F]
    {Is As Js Bs : ℕ → Type} [∀ j, Fintype (Is j)] [∀ j, Fintype (As j)]
    [∀ j, Fintype (Bs j)] [Nonempty (Is 0)]
    (H : ∀ j, Checks (Is j) (As j) (Js j) (Bs j)) {m : ℕ} (e : Is 0 × As 0 ≃ Fin m)
    {T K U : Type} [Fintype T] [Nonempty T] [Field K] {C : ClauseSet U}
    {b s : ℕ} (R : Reader K C (3*b) s (2*b)) {v : T → K} (hv : Function.Injective v)
    {r cap len N : ℕ} {μ β δ G : ℝ}
    (hb : 3 ≤ b) (hp : b^48 < Fintype.card T)
    (hμ : 0 ≤ μ) (hsmall : μ * (2*cost len)^r ≤ β)
    (hcap : (Fintype.card (Is 0) : ℝ) * G ≤ cap)
    (hd : δ ≤ 1/(64*↑(3*b:ℕ)*(↑(2*b:ℕ)+1)))
    (forward : (∃ x, Satisfies C x) → ∃ a, Consistent (H 0) a)
    (rounds : ∀ j < r, Wired (H j) (H (j+1)) len cap μ)
    (checks : Bounded (H r) N)
    (localToPaths : ∀ M : ℕ, 0 < M → M ≤ cap → ∀ y : Is r → As r → F,
      Clean (H r) y M ((N+1:ℝ)*(β*M)) ((2*N+1:ℝ)*(β*M)) →
      ∃ (L : Cube T (3*b) → Type) (_fin : ∀ x, Fintype (L x)), Nonempty (Paths R v L δ)) :
    ((∃ x, Satisfies C x) → ∃ w ∈ code F e (H 0), w ≠ 0 ∧ wt w ≤ Fintype.card (Is 0)) ∧
    ((¬ ∃ x, Satisfies C x) → ∀ w ∈ code F e (H 0), w ≠ 0 →
      (Fintype.card (Is 0) : ℝ) * G < (wt w : ℝ)) := by
  have hc : 1 ≤ cost len := by unfold cost; linarith [Nat.cast_nonneg (α:=ℝ) len]
  have h0 : 0 ≤ cost len := by linarith
  have hβ : 0 ≤ β := le_trans (by positivity) hsmall
  have hx := extracts_of_clean checks hβ localToPaths
  exact distance_from_tables H F e _ hc hμ hsmall hcap forward (step H F hμ rounds)
    (decode_tables hv (by omega) (fitting_size hb hp) hd hx)

end Transport

#print axioms Transport.source_distance
