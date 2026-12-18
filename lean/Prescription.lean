import PartialMoves
import GridDecode
open Finset AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T K I : Type} [Field K] [Fintype T] [Nonempty T]
  {v : T → K} {C : ClauseSet I} {n m B : ℕ}

def energy (f : Cube T n → Fin m → K) (q : ℕ → Cube T n → Fin m → K) :=
  ∑ i ∈ range n, err f (q i)

theorem prescribe (hv : Function.Injective v) (f : Cube T n → Fin m → K)
    (q : ℕ → Cube T n → Fin m → K)
    (h : ∀ i < n, ∀ z : Cube T n, (fun t => q i (setCoord n i t z)) ∈ lines v m B) :
    (polynomialAxis hv m B).Test (products hv m B n) f (energy f q) n := by
  induction n with
  | zero =>
    rw [energy,range_zero,sum_empty]
    exact .point f
  | succ n ih =>
    let a (t : T) := fun z : Cube T n => f (t,z)
    let b (t : T) (i : ℕ) := fun z : Cube T n => q (i+1) (t,z)
    let u (z : Cube T n) := fun t : T => q 0 (t,z)
    have hl (t : T) := ih (a t) (b t) (fun i hi z => h (i+1) (by omega) (t,z))
    have hu (z : Cube T n) : u z ∈ (polynomialAxis hv m B).L :=
      h 0 (by omega) (Classical.arbitrary T,z)
    have he : energy f q =
        𝔼 t, (energy (a t) (b t) + Axis.cross f u t) := by
      unfold energy
      rw [sum_range_succ',expect_add_distrib,expect_sum_comm]
      congr 1
      · apply sum_congr rfl
        intro i _
        exact err_product (T:=T) (X:=Cube T n) f (q (i+1))
      · exact err_product (T:=T) (X:=Cube T n) f (q 0)
    rw [he]
    exact .layer hu hl

omit [Field K] in
theorem err_component {X : Type} [Fintype X] (f g : X → Fin m → K) (j : Fin m) :
    err (fun x => f x j) (fun x => g x j) ≤ err f g :=
  expect_le_expect fun x _ => miss_image (fun z : Fin m → K => z j) (f x) (g x)

omit [Field K] [Nonempty T] in
theorem energy_part (f : Cube T n → Fin m → K) (q : ℕ → Cube T n → Fin m → K)
    (i : ℕ) (hi : i < n) : err f (q i) ≤ energy f q :=
  single_le_sum (f:=fun i => err f (q i)) (fun _ _ => err_nn _ _) (mem_range.mpr hi)

/-- Choose one occurrence, including its source point. The cost
bound is compared against the actual number of marked labels. -/
theorem choose_occurrence {X : Type} [Fintype X] [Nonempty X]
    {L : X → Type} [∀ w, Fintype (L w)] (cost : ∀ w, L w → ℝ)
    {δ : ℝ} (h : (𝔼 w, ∑ l, cost w l) < δ * (𝔼 w, (Fintype.card (L w) : ℝ))) :
    ∃ w, ∃ l, cost w l ≤ δ := by
  by_contra! he
  apply h.not_ge
  rw [mul_expect]
  apply expect_le_expect
  intro w _
  have hs := sum_le_sum (s:=univ) fun l _ => (he w l).le
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at hs
  exact hs

open Move

variable {A D : Type} [Fintype A]

def absent (f : Move A D) (a : A) : ℝ := if f.run a = none then 1 else 0

theorem absent_sum (f : Move A D) : ∑ a, absent f a = f.loss := by
  unfold absent loss failed
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem missed_sum {W : Type} (f g : Move A D) (u q : A → W)
    (he : ∀ a y, f.run a = some y → g.run a = some y → u a = q a) :
    ∑ a, miss (u a) (q a) ≤ f.loss + f.gap g := by
  let c (a : A) : ℝ := if f.run a ≠ g.run a then 1 else 0
  have h (a : A) : miss (u a) (q a) ≤ absent f a + c a := by
    by_cases hm : f.run a = g.run a
    · simp only [c,hm,ne_eq,not_true_eq_false,if_false,add_zero]
      cases hf : f.run a with
      | none => simpa [absent,hf] using miss_le (u a) (q a)
      | some y => simp [he a y hf (hm.symm.trans hf),miss,absent,hf]
    have hn : 0 ≤ absent f a := by unfold absent; split <;> norm_num
    simpa [c,hm] using (miss_le (u a) (q a)).trans (le_add_of_nonneg_left hn)
  have hc : ∑ a, c a = f.gap g := by
    unfold c gap differs
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hh := sum_le_sum (s:=univ) fun a _ => h a
  rwa [sum_add_distrib,absent_sum,hc] at hh

theorem iterate_swaps (r : ℕ → Move A D) (j : ℕ) :
    (r 0).gap (r j) ≤ ∑ i ∈ range j, (r i).gap (r (i+1)) := by
  induction j with
  | zero => simp [gap,differs]
  | succ j ih =>
    rw [sum_range_succ]
    exact (gap_triangle _ (r j) _).trans (add_le_add ih le_rfl)

theorem axis_mean {X : Type} [Fintype X] [Nonempty X]
    {L : X → Type} [∀ x, Fintype (L x)] {W : Type}
    (p : ∀ w x, Move (L w) (L x)) (r : ℕ → ∀ w x, Move (L w) (L x))
    (f q : ∀ w, L w → X → W)
    (he : ∀ w a x y, (p w x).run a = some y → (r n w x).run a = some y → f w a x = q w a x)
    (h0 : ∀ w x, r 0 w x = p w x)
    {b c : ℝ} (hp : (𝔼 w, 𝔼 x, (p w x).loss) ≤ b)
    (hr : ∀ i < n, (𝔼 w, 𝔼 x, (r i w x).gap (r (i+1) w x)) ≤ c) :
    (𝔼 w, ∑ a, err (f w a) (q w a)) ≤ b + n*c := by
  have h (w x : X) : ∑ a, miss (f w a x) (q w a x) ≤
      (p w x).loss + ∑ i ∈ range n, (r i w x).gap (r (i+1) w x) := by
    refine (missed_sum (p w x) (r n w x) _ _ (fun a y => he w a x y)).trans
      (add_le_add le_rfl ?_)
    have ht := iterate_swaps (fun i => r i w x) n
    rw [h0] at ht
    exact ht
  have hl := expect_le_expect (s:=univ) fun w _ =>
    expect_le_expect (s:=univ) fun x _ => h w x
  simp only [expect_add_distrib,expect_sum_comm] at hl
  refine hl.trans (add_le_add hp ?_)
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s:=range n) fun i hi => hr i (mem_range.mp hi))

variable {L : Cube T n → Type} [∀ w, Fintype (L w)]

def undefinedAt (p : ∀ w x, Move (L w) (L x)) (w : Cube T n) (a : L w) :=
  𝔼 x, absent (p w x) a

omit [Nonempty T] in
theorem undefined_mean (p : ∀ w x, Move (L w) (L x)) :
    (𝔼 w, ∑ a, undefinedAt p w a) = 𝔼 w, 𝔼 x, (p w x).loss := by
  unfold undefinedAt
  apply expect_congr rfl
  intro w _
  rw [← expect_sum_comm]
  simp_rw [absent_sum]

omit [Field K] [Nonempty T] in
theorem energy_mean (f : ∀ w, L w → Cube T n → Fin m → K)
    (q : ∀ w, L w → ℕ → Cube T n → Fin m → K) {b : ℝ}
    (h : ∀ i < n, (𝔼 w, ∑ a, err (f w a) (q w a i)) ≤ b) :
    (𝔼 w, ∑ a, energy (f w a) (q w a)) ≤ n*b := by
  have he (w : Cube T n) : ∑ a, energy (f w a) (q w a) =
      ∑ i ∈ range n, ∑ a, err (f w a) (q w a i) := sum_comm
  simp_rw [he]
  rw [expect_sum_comm]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s:=range n) fun i hi => h i (mem_range.mp hi))

omit [Field K] in
/-- An occurrence is selected only after averaging all directions
and all swaps over the same source and destination. -/
theorem occurrence (p : ∀ w x, Move (L w) (L x))
    (r : ℕ → ℕ → ∀ w x, Move (L w) (L x))
    (f : ∀ w, L w → Cube T n → Fin m → K)
    (q : ∀ w, L w → ℕ → Cube T n → Fin m → K)
    (he : ∀ i < n, ∀ w a x y, (p w x).run a = some y → (r i n w x).run a = some y →
      f w a x = q w a i x)
    (h0 : ∀ i < n, ∀ w x, r i 0 w x = p w x)
    {b c δ : ℝ} (hp : (𝔼 w, 𝔼 x, (p w x).loss) ≤ b)
    (hr : ∀ i < n, ∀ j < n, (𝔼 w, 𝔼 x, (r i j w x).gap (r i (j+1) w x)) ≤ c)
    (hs : b + n*(b+n*c) < δ * (𝔼 w, (Fintype.card (L w) : ℝ))) :
    ∃ w, ∃ a : L w, undefinedAt p w a + energy (f w a) (q w a) ≤ δ := by
  have ht := energy_mean f q (fun i hi =>
    axis_mean p (r i) f (fun w a => q w a i) (he i hi) (h0 i hi) hp (hr i hi))
  apply choose_occurrence (fun w a => undefinedAt p w a + energy (f w a) (q w a))
  simp only [sum_add_distrib,expect_add_distrib,undefined_mean]
  exact lt_of_le_of_lt (add_le_add hp ht) hs

#print axioms occurrence
#print axioms prescribe
end Transport
