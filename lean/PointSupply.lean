import PlaneSquare
import RankRoutes
open AxisFit Finset WeightedTables
open scoped Classical BigOperators
noncomputable section
namespace Transport

variable {A B T : Type} [Fintype A] [Fintype B] [Fintype T] [Nonempty T]
  {n : ℕ} {a b δ : ℝ}

theorem retained (f : Move A B) : (Fintype.card A : ℝ) ≤ Fintype.card B + f.loss := by
  have hs : univ \ f.failed ⊆ f.pulls univ := by
    intro x hx
    have hn := (mem_sdiff.mp hx).2
    cases h : f.run x with
    | none => exact False.elim (hn (mem_filter.mpr ⟨mem_univ _,h⟩))
    | some y => exact mem_filter.mpr ⟨mem_univ _,y,mem_univ _,h⟩
  have he := (card_le_card hs).trans (f.pull_bound univ)
  have hh := card_sdiff_add_card_eq_card (subset_univ f.failed)
  rw [card_univ] at he hh
  unfold Move.loss
  exact_mod_cast (show Fintype.card A ≤ Fintype.card B + f.failed.card by omega)

/-- A large point spreads mass by resampling one direction at a
time. The ending point is uniform irrespective of the starting point. -/
theorem resample (mass : Cube T n → ℝ)
    (h : ∀ z, ∀ i < n, mass z ≤ (𝔼 t, mass (setCoord n i t z)) + a) (z : Cube T n) :
    mass z ≤ (𝔼 x, mass x) + n*a := by
  induction n with
  | zero =>
    cases z
    change mass () ≤ (𝔼 _x : Unit, mass ()) + (↑(0:ℕ):ℝ)*a
    rw [Fintype.expect_const]
    simp
  | succ n ih =>
    obtain ⟨s,y⟩ := z
    have h1 := h (s,y) 0 (by omega)
    have h2 (t : T) := ih (fun x => mass (t,x))
      (fun x i hi => h (t,x) (i+1) (by omega)) y
    have ht := expect_le_expect (s:=univ) fun t _ => h2 t
    rw [expect_add_distrib,Fintype.expect_const] at ht
    have hp : (𝔼 z, mass z) = 𝔼 t : T, 𝔼 x : Cube T n, mass (t,x) := by
      change (𝔼 z : T × Cube T n, mass z) = _
      rw [← univ_product_univ]
      exact expect_product univ univ (fun z : T × Cube T n => mass z)
    rw [hp,Nat.cast_succ]
    change mass (s,y) ≤ (𝔼 t, mass (t,y)) + a at h1
    linarith only [h1,ht]

variable {L : Cube T n → Type} [∀ x, Fintype (L x)]

/-- Line support is at least the size of the chosen point minus
the comparison error, even if this point has many collisions. -/
theorem one_line {F : Type} [Field F] (f : A → B) (x : A → F) (y : B → F)
    (he : (Δ (push f x) y : ℝ) ≤ b) : ((supp y).card : ℝ) ≤ (supp x).card + b := by
  have ht := Shortening.sizes y (push f x)
  rw [Shortening.symm] at ht
  exact ht.trans (add_le_add (Nat.cast_le.mpr (contraction _ _)) he)

structure Supply (L : Cube T n → Type) [∀ x, Fintype (L x)] (M a e : ℝ) : Prop where
  start : ∃ z, M ≤ (Fintype.card (L z) : ℝ) + 2*a
  line : ∀ z, ∀ i < n, ∃ (Y : Type) (_f : Fintype Y)
      (down : ∀ t, Move Y (L (setCoord n i t z))),
      (Fintype.card (L z) : ℝ) ≤ Fintype.card Y + e ∧ (𝔼 t, (down t).loss) ≤ a

theorem mass_bound {M e : ℝ} (h : Supply L M a e) :
    M - 2*a - n*(a+e) ≤ 𝔼 z, (Fintype.card (L z) : ℝ) := by
  let mass (x : Cube T n) := (Fintype.card (L x) : ℝ)
  have hs (z : Cube T n) (i : ℕ) (hi : i < n) :
      mass z ≤ (𝔼 t, mass (setCoord n i t z)) + (a+e) := by
    obtain ⟨Y,hy,down,hs,hc⟩ := h.line z i hi
    have ht := le_expect univ_nonempty (fun t _ => retained (down t))
    rw [expect_add_distrib] at ht
    unfold mass
    linarith only [ht,hs,hc]
  obtain ⟨z,hz⟩ := h.start
  have hm := resample mass hs z
  unfold mass at hm
  linarith only [hz,hm]

omit [Fintype T] [Nonempty T] in
theorem from_largest {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (dest : Ω → Cube T n) (p : ∀ ω, Move A (L (dest ω))) {k : ℕ}
    (hw : Walk Ω a p k) (hk : k ≤ 2) (ha : 0 ≤ a) :
    ∃ z, (Fintype.card A : ℝ) ≤ Fintype.card (L z) + 2*a := by
  have hb := hw.bound
  obtain ⟨ω,hω⟩ := Reconstruction.pick (fun ω => (p ω).loss)
  have he := hω.trans hb
  have h2 : (k:ℝ) ≤ 2 := by exact_mod_cast hk
  exact ⟨dest ω,(retained _).trans (add_le_add le_rfl (he.trans
    (mul_le_mul_of_nonneg_right h2 ha)))⟩

variable {K I : Type} [Field K] {C : ClauseSet I} {m B' : ℕ} {v : T → K}
    {R : Reader K C n m B'}

/-- Two incidences per direction in the original walk, and a
rectangle per adjacent swap. Following n swaps permits identity
padding on shorter routes. -/
theorem paths_of_supply {M e : ℝ} (h : Supply L M a e)
    (p : ∀ w x, Move (L w) (L x)) (r : ℕ → ℕ → ∀ w x, Move (L w) (L x))
    (value : ∀ x, L x → Fin m → K)
    (valid : ∀ x y j, R.residual j (sample v n x) (value x y) = 0)
    (q : ∀ w, L w → ℕ → Cube T n → Fin m → K)
    (ordered : ∀ i < n, ∀ w x, r i 0 w x = p w x)
    (reaches : ∀ i < n, ∀ w l x y, (r i n w x).run l = some y → q w l i x = value x y)
    (lines : ∀ w l, ∀ i < n, ∀ z, (fun t => q w l i (setCoord n i t z)) ∈ AxisFit.lines v m B')
    (directions : ∀ j, ∀ i ∈ R.outside j, i < n)
    (constants : ∀ j, ∀ i ∈ R.outside j, ∀ w l t z, q w l i (setCoord n i t z) j = q w l i z j)
    (walk : Walk (Cube T n × Cube T n) a (fun z => p z.1 z.2) (2*n))
    (squares : ∀ i < n, ∀ j < n,
      (𝔼 z : Cube T n × Cube T n, (r i j z.1 z.2).gap (r i (j+1) z.1 z.2)) ≤ 14*a)
    (hd : 0 ≤ δ)
    (room : 2*n*a + n*(2*n*a + n*(14*a)) < δ * (M - 2*a - n*(a+e))) :
    Nonempty (Paths R v L δ) := by
  refine ⟨⟨p,r,value,valid,q,ordered,reaches,lines,directions,constants,
    2*n*a,14*a,?_,?_,room.trans_le (mul_le_mul_of_nonneg_left (mass_bound h) hd)⟩⟩
  · have hw := walk.bound
    rw [meanLoss,← univ_product_univ,expect_product,Nat.cast_mul,Nat.cast_ofNat] at hw
    exact hw
  intro i hi j hj
  have hs := squares i hi j hj
  rw [← univ_product_univ,expect_product] at hs
  exact hs

#print axioms from_largest
#print axioms one_line
#print axioms paths_of_supply
end Transport
