import GridIncidences
open Finset AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T I K : Type} [Nonempty T] {n m B : ℕ}

theorem flip_target (i : ℕ) (z : Pair T n) :
    setCoord n i (coord n i (flip i z).1) z.1 = (flip i z).1 := by
  have h := set_coord i (flip i z).1
  exact (set_twice i (coord n i (flip i z).1) (coord n i z.2) z.1).symm.trans h

variable [Fintype T] {a k e : ℝ}

theorem grid_average (f : Cube T n → ℝ) (i : ℕ)
    (h : ∀ x, (𝔼 t, f (setCoord n i t x)) ≤ a) : (𝔼 x, f x) ≤ a := by
  rw [← set_avg f i,expect_comm]
  exact expect_le univ_nonempty fun x _ => h x

theorem sample_average (f : Cube T n → ℝ) (l : List ℕ) (h : (𝔼 x, f x) ≤ a) :
    (𝔼 z : Pair T n, f (travel l z).1) ≤ a := by
  rw [travel_avg l (fun z => f z.1),← univ_product_univ,expect_product]
  simpa only [Fintype.expect_const] using h

namespace Incidences
variable [Field K] {C : ClauseSet I} {L : Cube T n → Type} [∀ x, Fintype (L x)]
    {R : Reader K C n m B} {v : T → K} {H : Incidences R v L}

/-- One parent at a time, with the parent fixed throughout the average. -/
structure Budget (H : Incidences R v L) (a e : ℝ) : Prop where
  size : ∀ i < n, ∀ x, (Fintype.card (L x) : ℝ) ≤ Fintype.card (H.line i x).A + e
  down : ∀ i < n, ∀ x, (𝔼 t, ((H.line i x).edge (setCoord n i t x)).down.loss) ≤ a
  up : ∀ i < n, ∀ x, (𝔼 t, ((H.line i x).edge (setCoord n i t x)).up.loss) ≤ a
  child : ∀ i < n, ∀ j < n, i ≠ j → ∀ x,
    (𝔼 t, ((H.plane i j x).edge i (setCoord n j t x)).down.loss) ≤ a
  parent : ∀ i < n, ∀ j < n, i ≠ j → ∀ x,
    (𝔼 t, ((H.plane i j x).edge i (setCoord n j t x)).up.loss) ≤ a

def Large (H : Incidences R v L) (k : ℝ) : Prop :=
  (∃ x, k ≤ (Fintype.card (L x) : ℝ)) ∨
  (∃ i < n, ∃ x, k ≤ (Fintype.card (H.line i x).A : ℝ)) ∨
  ∃ i < n, ∃ j < n, i ≠ j ∧ ∃ x, k ≤ (Fintype.card (H.plane i j x).P : ℝ)

namespace Budget
variable (h : Budget H a e)
include h

theorem supply (ha : 0 ≤ a) (hk : Large H k) : Supply L k a e := by
  refine ⟨?_,fun x i hi => ⟨_,(H.line i x).fin,
    fun t => ((H.line i x).edge (setCoord n i t x)).down,h.size i hi x,h.down i hi x⟩⟩
  have line (i : ℕ) (hi : i < n) (x : Cube T n) :
      ∃ z, (Fintype.card (H.line i x).A : ℝ) ≤ Fintype.card (L z) + a := by
    obtain ⟨t,ht⟩ := Reconstruction.pick (fun t => ((H.line i x).edge (setCoord n i t x)).down.loss)
    exact ⟨_,(retained _).trans (add_le_add le_rfl (ht.trans (h.down i hi x)))⟩
  rcases hk with ⟨x,hx⟩|⟨i,hi,x,hx⟩|⟨i,hi,j,hj,hn,x,hx⟩
  · exact ⟨x,by linarith⟩
  · obtain ⟨z,hz⟩ := line i hi x
    exact ⟨z,by linarith⟩
  obtain ⟨t,ht⟩ := Reconstruction.pick (fun t => ((H.plane i j x).edge i (setCoord n j t x)).down.loss)
  have hh := (retained _).trans (add_le_add le_rfl (ht.trans (h.child i hi j hj hn x)))
  obtain ⟨z,hz⟩ := line i hi (setCoord n j t x)
  exact ⟨z,by linarith only [hx,hh,hz]⟩

theorem down_avg {i : ℕ} (hi : i < n) : (𝔼 x, H.lineDown i x) ≤ a := by
  apply grid_average _ i
  intro x
  refine le_trans (le_of_eq ?_) (h.down i hi x)
  apply expect_congr rfl
  intro t _
  exact congrArg (fun u : GridLine L (Fin m → K) => (u.edge (setCoord n i t x)).down.loss)
    (H.stable i x t)

theorem up_avg {i : ℕ} (hi : i < n) : (𝔼 x, H.lineUp i x) ≤ a := by
  apply grid_average _ i
  intro x
  refine le_trans (le_of_eq ?_) (h.up i hi x)
  apply expect_congr rfl
  intro t _
  exact congrArg (fun u : GridLine L (Fin m → K) => (u.edge (setCoord n i t x)).up.loss)
    (H.stable i x t)

theorem child_avg {i j : ℕ} (hi : i < n) (hj : j < n) (hn : i ≠ j) :
    (𝔼 x, H.planeDown i j x) ≤ a := by
  apply grid_average _ j
  intro x
  refine le_trans (le_of_eq ?_) (h.child i hi j hj hn x)
  apply expect_congr rfl
  intro t _
  exact congrArg (fun u : GridPlane H.line => (u.edge i (setCoord n j t x)).down.loss)
    (H.fixed i j x t)

theorem parent_avg {i j : ℕ} (hi : i < n) (hj : j < n) (hn : i ≠ j) :
    (𝔼 x, H.planeUp i j x) ≤ a := by
  apply grid_average _ j
  intro x
  refine le_trans (le_of_eq ?_) (h.parent i hi j hj hn x)
  apply expect_congr rfl
  intro t _
  exact congrArg (fun u : GridPlane H.line => (u.edge i (setCoord n j t x)).up.loss)
    (H.fixed i j x t)

theorem toll_avg {i j : ℕ} (hi : i < n) (hj : j < n) (hn : i ≠ j) (l r : List ℕ) :
    (𝔼 z, H.toll i j (travel l z).1 (travel r z).1) ≤ 3*a := by
  simp only [toll,expect_add_distrib]
  linarith only [sample_average _ l (h.child_avg hi hj hn),sample_average _ l (h.down_avg hi),
    sample_average _ r (h.down_avg hi)]

theorem cost_step (i : ℕ) (hi : i < n) :
    (𝔼 z : Pair T n, (H.jump i z.1 (flip i z).1).loss) ≤ 2*a := by
  have hb := expect_le_expect (s:=univ) fun z _ => H.jump_loss i (flip_target i z)
  rw [expect_add_distrib] at hb
  apply hb.trans
  rw [two_mul]
  exact add_le_add (sample_average _ [] (h.up_avg hi)) (sample_average _ [i] (h.down_avg hi))

theorem cost_swap (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (hn : i ≠ j) :
    (𝔼 z, crossGap H.jump i j z) ≤ 14*a := by
  have hb (z : Pair T n) : crossGap H.jump i j z ≤
      H.lineUp i z.1 + H.planeUp i j z.1 +
      ((H.toll i j z.1 (flip i z).1 + H.toll j i (flip i z).1 (flip j (flip i z)).1) +
       (H.toll j i z.1 (flip j z).1 + H.toll i j (flip j z).1 (flip j (flip i z)).1)) := by
    apply H.cost_square hi hj hn _ _ _ _ (flip_target i z) (flip_target j z)
      (flip_target j (flip i z))
    rw [flip_comm hn.symm]
    exact flip_target i (flip j z)
  have hu := expect_le_expect (s:=univ) fun z _ => hb z
  simp only [expect_add_distrib] at hu
  apply hu.trans
  refine le_trans (add_le_add
    (add_le_add (sample_average _ [] (h.up_avg hi)) (sample_average _ [] (h.parent_avg hi hj hn)))
    (add_le_add (add_le_add (h.toll_avg hi hj hn [] [i]) (h.toll_avg hj hi hn.symm [i] [i,j]))
      (add_le_add (h.toll_avg hj hi hn.symm [] [j]) (h.toll_avg hi hj hn [j] [i,j])))) ?_
  linarith

/-- The complete coordinate transport, using only one-slice estimates. -/
theorem paths (ha : 0 ≤ a) (he : e ≤ a) (hn : 0 < n) (hl : Large H k)
    (hk : 1200*(n:ℝ)^3*(B+1)*a < k) :
    Nonempty (Paths R v L (1/(64*(n:ℝ)*(B+1)))) :=
  H.offers.paths (h.supply ha hl) ha he hn hk h.cost_step h.cost_swap

end Budget
end Incidences
end Transport
#print axioms Transport.Incidences.Budget.supply
#print axioms Transport.Incidences.Budget.paths
