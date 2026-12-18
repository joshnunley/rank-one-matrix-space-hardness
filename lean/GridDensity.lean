import SampleGrid
open Polynomial Finset
open scoped Classical BigOperators
noncomputable section
namespace AxisFit
variable {T K : Type} [Field K] [Fintype T] [Nonempty T] {n D : ℕ} {v : T → K}

theorem line_density (hv : Function.Injective v) {p : K[X]}
    (hp : p.natDegree ≤ D) (a : K) :
    miss (eval a p) 0 ≤ (𝔼 t, miss (eval (v t) p) 0) + (D:ℝ)/Fintype.card T := by
  by_cases h : eval a p = 0
  · rw [miss,if_pos h]
    exact add_nonneg (expect_nonneg fun _ _ => miss_nn _ _) (by positivity)
  have hn : p ≠ 0 := by intro he; simp [he] at h
  let S := univ.filter fun t => eval (v t) p = 0
  have hc : S.card ≤ D := by
    rw [← card_image_of_injective S hv]
    apply le_trans _ hp
    apply card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show x ∈ S.image v from hx)
    exact (mem_roots hn).mpr ((mem_filter.mp ht).2)
  have hz (t : T) : (if t ∈ S then (1:ℝ) else 0) + miss (eval (v t) p) 0 = 1 := by
    by_cases ht : eval (v t) p = 0 <;> simp [S,miss,ht,mem_filter]
  have ht := sum_congr (s₁:=univ) rfl (fun t _ => hz t)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at ht
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  rw [miss,if_neg h,Fintype.expect_eq_sum_div_card,← add_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  linarith only [ht,Nat.cast_le (α:=ℝ) |>.mpr hc]

/-- A nonzero value anywhere forces many nonzero values on the grid.
This version uses the sum of the individual degree bounds. -/
theorem density (hv : Function.Injective v) {f : Cube K n → K} (hf : low n D f) (z : Cube K n) :
    miss (f z) 0 ≤ (𝔼 x, miss (f (sample v n x)) 0) + n * ((D:ℝ)/Fintype.card T) := by
  induction n with
  | zero =>
    cases z
    change miss (f ()) 0 ≤ (𝔼 _x : Unit, miss (f ()) 0) + (↑(0:ℕ):ℝ) * _
    simp
  | succ n ih =>
    obtain ⟨a,y⟩ := z
    have h1 := ih (hf.1 a) y
    have h2 (x : Cube T n) : miss (f (a,sample v n x)) 0 ≤
        (𝔼 t, miss (f (v t,sample v n x)) 0) + (D:ℝ)/Fintype.card T := by
      obtain ⟨p,hp,he⟩ := hf.2 (sample v n x)
      simpa only [he] using line_density hv hp a
    have h3 := expect_le_expect (s:=univ) fun x _ => h2 x
    rw [expect_add_distrib,Fintype.expect_const,expect_comm] at h3
    have hid : (𝔼 x, miss (f (sample v (n+1) x)) 0) =
        𝔼 t, 𝔼 x, miss (f (v t,sample v n x)) 0 := by
      change (𝔼 z : T × Cube T n, miss (f (v z.1,sample v n z.2)) 0) = _
      rw [← univ_product_univ,expect_product]
    rw [hid,Nat.cast_succ]
    linarith only [h1,h3]

theorem identity (hv : Function.Injective v) {f : Cube K n → K} (hf : low n D f)
    (hc : (𝔼 x, miss (f (sample v n x)) 0) + n * ((D:ℝ)/Fintype.card T) < 1) :
    ∀ z, f z = 0 := by
  intro z
  have ht := (density hv hf z).trans_lt hc
  by_contra hn
  rw [miss,if_neg hn] at ht
  exact lt_irrefl _ ht

def setCoord {S : Type} : ∀ n, ℕ → S → Cube S n → Cube S n
  | 0, _, _, _ => ()
  | _+1, 0, a, z => (a,z.2)
  | n+1, i+1, a, z => (z.1,setCoord n i a z.2)

theorem set_twice {S : Type} (i : ℕ) (a b : S) (z : Cube S n) :
    setCoord n i a (setCoord n i b z) = setCoord n i a z := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (fun q : Cube S n => (z.1,q)) (ih i z.2)

omit [Fintype T] [Nonempty T] [Field K] in
theorem set_sample (v : T → K) (i : ℕ) (a : T) (z : Cube T n) :
    sample v n (setCoord n i a z) = setCoord n i (v a) (sample v n z) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (fun q : Cube K n => (v z.1,q)) (ih i z.2)

theorem low_set {f : Cube K n → K} (hf : low n D f) (i : ℕ) (a : K) :
    low n D (fun z => f (setCoord n i a z)) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    cases i with
    | zero =>
      exact ⟨fun _ => hf.1 a, fun y => ⟨C (f (a,y)),by simp,fun _ => eval_C⟩⟩
    | succ i =>
      exact ⟨fun b => ih (hf.1 b) i,fun y => hf.2 (setCoord n i a y)⟩

theorem set_avg (f : Cube T n → ℝ) (i : ℕ) :
    (𝔼 a, 𝔼 z, f (setCoord n i a z)) = 𝔼 z, f z := by
  induction n generalizing i with
  | zero =>
    change (𝔼 _a : T, 𝔼 _z : Unit, f ()) = 𝔼 z : Unit, f z
    rw [Fintype.expect_const,Fintype.expect_const]
  | succ n ih =>
    have hprod (g : Cube T (n+1) → ℝ) :
        (𝔼 z, g z) = 𝔼 t : T, 𝔼 z : Cube T n, g (t,z) := by
      change (𝔼 z : T × Cube T n, g z) = _
      rw [← univ_product_univ]
      exact expect_product univ univ (fun z : T × Cube T n => g z)
    rw [hprod f]
    apply Eq.trans (expect_congr rfl (fun a _ => hprod (fun z => f (setCoord (n+1) i a z))))
    cases i with
    | zero => simp [setCoord]
    | succ i =>
      rw [expect_comm]
      apply expect_congr rfl
      intro t _
      exact ih (fun z => f (t,z)) i

/-- If the line prescriptions for one component are constant in
direction i, a sufficiently close fit ignores that coordinate globally. -/
theorem independent (hv : Function.Injective v) {f : Cube K n → K} (hf : low n D f)
    (p : Cube T n → K) (i : ℕ) (hp : ∀ a z, p (setCoord n i a z) = p z)
    (hsmall : 2 * err (fun x => f (sample v n x)) p + n*((D:ℝ)/Fintype.card T) < 1) :
    ∀ a z, f (setCoord n i a z) = f z := by
  let b (x : Cube T n) := miss (f (sample v n x)) (p x)
  obtain ⟨a,ha⟩ := Reconstruction.pick (fun a => 𝔼 x, b (setCoord n i a x))
  rw [set_avg] at ha
  let g := fun z => f (setCoord n i (v a) z)
  have hstep (x : Cube T n) : miss (f (sample v n x) - g (sample v n x)) 0 ≤
      b x + b (setCoord n i a x) := by
    unfold b g
    rw [hp, set_sample]
    simp only [miss,sub_eq_zero]
    split_ifs <;> norm_num
    grind
  have he := expect_le_expect (s:=univ) fun x _ => hstep x
  rw [expect_add_distrib] at he
  have hzero := identity hv (low_sub hf (low_set hf i (v a))) (by
    change 2 * (𝔼 x, b x) + _ < 1 at hsmall
    change (𝔼 x, miss (f (sample v n x) - g (sample v n x)) 0) + _ < 1
    linarith only [ha,hsmall,he])
  intro c z
  have ht := sub_eq_zero.mp (hzero (setCoord n i c z))
  rw [set_twice] at ht
  exact ht.trans (sub_eq_zero.mp (hzero z)).symm

#print axioms identity
#print axioms independent
end AxisFit
