import Prescription
open Finset AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T K I : Type} [Field K] [Fintype T] [Nonempty T]
  {v : T → K} {C : ClauseSet I} {n m B : ℕ} {δ : ℝ}

/-- A coordinate route, n orders interpolating to each alternative
order (pad with identical routes), endpoint values and prescriptions.
The two averaged error estimates must hold before choosing a source. -/
structure Paths (R : Reader K C n m B) (v : T → K) (L : Cube T n → Type)
    [∀ x, Fintype (L x)] (δ : ℝ) where
  p : ∀ w x, Move (L w) (L x)
  r : ℕ → ℕ → ∀ w x, Move (L w) (L x)
  value : ∀ x, L x → Fin m → K
  valid : ∀ x y j, R.residual j (sample v n x) (value x y) = 0
  q : ∀ w, L w → ℕ → Cube T n → Fin m → K
  ordered : ∀ i < n, ∀ w x, r i 0 w x = p w x
  reaches : ∀ i < n, ∀ w a x y, (r i n w x).run a = some y → q w a i x = value x y
  lines : ∀ w a, ∀ i < n, ∀ z, (fun t => q w a i (setCoord n i t z)) ∈ AxisFit.lines v m B
  directions : ∀ j, ∀ i ∈ R.outside j, i < n
  constants : ∀ j, ∀ i ∈ R.outside j, ∀ w a t z, q w a i (setCoord n i t z) j = q w a i z j
  b : ℝ
  c : ℝ
  missing : (𝔼 w, 𝔼 x, (p w x).loss) ≤ b
  swaps : ∀ i < n, ∀ j < n, (𝔼 w, 𝔼 x, (r i j w x).gap (r i (j+1) w x)) ≤ c
  enough : b + n*(b+n*c) < δ * (𝔼 w, (Fintype.card (L w) : ℝ))

variable {R : Reader K C n m B} {L : Cube T n → Type} [∀ x, Fintype (L x)]
  (H : Paths R v L δ)

def Paths.data (w : Cube T n) (a : L w) (x : Cube T n) : Fin m → K :=
  ((H.p w x).run a).elim 0 (H.value x)

theorem Paths.local_data (hv : Function.Injective v) (H : Paths R v L δ) :
    ∃ f E, E ≤ δ ∧ R.LocalData hv f E δ := by
  have h (i : ℕ) (hi : i < n) (w : Cube T n) (a : L w) (x : Cube T n) (y : L x)
      (hp : (H.p w x).run a = some y) (hr : (H.r i n w x).run a = some y) :
      H.data w a x = H.q w a i x := by
    rw [Paths.data,hp,H.reaches i hi w a x y hr]
    rfl
  obtain ⟨w,a,ha⟩ := occurrence H.p H.r H.data H.q h H.ordered H.missing H.swaps H.enough
  have h1 : 0 ≤ undefinedAt H.p w a := by
    apply expect_nonneg
    intro x _
    unfold absent
    split <;> norm_num
  have h2 : 0 ≤ energy (H.data w a) (H.q w a) := sum_nonneg fun _ _ => err_nn _ _
  have hn : energy (H.data w a) (H.q w a) ≤ δ := by linarith
  refine ⟨H.data w a,_,hn,prescribe hv _ _ (H.lines w a),?_,?_⟩
  · intro j
    refine le_trans ?_ (show undefinedAt H.p w a ≤ δ by linarith)
    apply expect_le_expect
    intro z _
    cases he : (H.p w z).run a with
    | none =>
      rw [absent,if_pos he]
      exact miss_le _ _
    | some y =>
      simp [Paths.data,absent,he,H.valid,miss]
  intro j i hi
  refine ⟨fun z => H.q w a i z j,H.constants j i hi w a,?_⟩
  exact (err_component (H.data w a) (H.q w a i) j).trans
    ((energy_part _ _ i (H.directions j i hi)).trans hn)

structure Margin (T : Type) [Fintype T] (n B : ℕ) (δ : ℝ) : Prop where
  pos : 0 < n
  big : 128*n*(B+1)^2 ≤ Fintype.card T
  total : δ ≤ 1/(64*(n:ℝ)*(B+1))
  checks : Reader.fitCost T n B δ + δ + n * ((↑(4*B:ℕ):ℝ)/Fintype.card T) < 1
  constant : 2*(Reader.fitCost T n B δ + δ) + n * ((B:ℝ)/Fintype.card T) < 1

theorem sound (hv : Function.Injective v) (h : Margin T n B δ)
    (H : Paths R v L δ) : ∃ x, Satisfies C x := by
  obtain ⟨f,E,he,hd⟩ := H.local_data hv
  have hc : Reader.fitCost T n B E ≤ Reader.fitCost T n B δ := by
    unfold Reader.fitCost
    linarith
  exact R.decode hv hd h.pos h.big (he.trans h.total)
    (by linarith only [h.checks,hc]) (by linarith only [h.constant,hc])

end Transport

#print axioms Transport.sound
