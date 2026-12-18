import Trails
open Finset AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
open Move

variable {T K I : Type} [Nonempty T] {n m B : ℕ} {L : Cube T n → Type}

theorem unchanged (l : List ℕ) (i : ℕ) (hi : i ∉ l) (z : Pair T n) :
    coord n i (travel l z).1 = coord n i z.1 := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih =>
    have h : i ≠ j := fun he => hi (by simp [he])
    rw [travel,ih (fun he => hi (List.mem_cons_of_mem _ he))]
    exact coord_other h _ _

def before (i : ℕ) (w x : Cube T n) := setCoord n i (coord n i w) x

theorem last_point (i : ℕ) (w x : Cube T n) :
    (flip i (travel (orders n i).rest (w,x))).1 = x := by
  have h := (orders n i).perm (w,x)
  rw [travel_append] at h
  exact (congrArg Prod.fst h).trans (travel_range (w,x))

theorem penultimate (i : ℕ) (w x : Cube T n) :
    (travel (orders n i).rest (w,x)).1 = before i w x := by
  let z := travel (orders n i).rest (w,x)
  have he : coord n i z.1 = coord n i w :=
    unchanged _ i (orders n i).omitDir (w,x)
  have ht : setCoord n i (coord n i z.2) z.1 = x := last_point i w x
  change z.1 = setCoord n i (coord n i w) x
  exact (set_coord i z.1).symm.trans (by rw [he,← ht,set_twice])

theorem end_step (d : Steps L) (i : ℕ) (hi : i < n) (w x : Cube T n) :
    trail d ((orders n i).plan n) (w,x) x =
      trail d (orders n i).rest (w,x) (before i w x) ≫ₘ d i (before i w x) x := by
  let z := travel (orders n i).rest (w,x)
  have hu : z = (before i w x,z.2) := Prod.ext (penultimate i w x) rfl
  have he : (flip i (before i w x,z.2)).1 = x :=
    (congrArg (fun q => (flip i q).1) hu.symm).trans (last_point i w x)
  rw [(orders n i).last hi,trail_append _ _ _ _ _ _ hu,trail,trail,he,pass_self,stay_right]

variable [Field K] {v : T → K} {C : ClauseSet I}

structure Offers (R : Reader K C n m B) (v : T → K) (L : Cube T n → Type) where
  d : Steps L
  value : ∀ x, L x → Fin m → K
  valid : ∀ x y j, R.residual j (sample v n x) (value x y) = 0
  directions : ∀ j, ∀ i ∈ R.outside j, i < n
  give : ℕ → ∀ x, L x → T → Fin m → K
  poly : ∀ i < n, ∀ x a, give i x a ∈ lines v m B
  flat : ∀ j, ∀ i ∈ R.outside j, ∀ x a t u, give i x a t j = give i x a u j
  agree : ∀ i < n, ∀ x y a b, setCoord n i (coord n i y) x = y →
    (d i x y).run a = some b → give i x a (coord n i y) = value y b

namespace Offers
variable {R : Reader K C n m B} (H : Offers R v L)

def lineAt (w : Cube T n) (a : L w) (i : ℕ) (x : Cube T n) : T → Fin m → K :=
  ((trail H.d (orders n i).rest (w,x) (before i w x)).run a).elim 0 (H.give i (before i w x))

theorem fixed (w : Cube T n) (a : L w) (i : ℕ) (x : Cube T n) (t : T) :
    H.lineAt w a i (setCoord n i t x) = H.lineAt w a i x := by
  have he : before i w (setCoord n i t x) = before i w x := set_twice i _ _ _
  rw [lineAt,lineAt,he,trail_fixed H.d _ i (orders n i).omitDir]

def predict (w : Cube T n) (a : L w) (i : ℕ) (x : Cube T n) :=
  H.lineAt w a i x (coord n i x)

theorem reaches (i : ℕ) (hi : i < n) (w : Cube T n) (a : L w) (x : Cube T n) (b : L x)
    (h : (trail H.d ((orders n i).plan n) (w,x) x).run a = some b) :
    H.predict w a i x = H.value x b := by
  rw [end_step _ _ hi] at h
  have he : setCoord n i (coord n i x) (before i w x) = x := by
    rw [before,set_twice,set_coord]
  unfold predict lineAt
  cases hg : (trail H.d (orders n i).rest (w,x) (before i w x)).run a with
  | none => simp [thenDo,hg] at h
  | some c => exact H.agree i hi _ x c b he (by simpa [thenDo,hg] using h)

theorem prescribed (w : Cube T n) (a : L w) (i : ℕ) (hi : i < n) (x : Cube T n) :
    (fun t => H.predict w a i (setCoord n i t x)) ∈ lines v m B := by
  simp only [predict,fixed,coord_set hi]
  unfold lineAt
  cases (trail H.d (orders n i).rest (w,x) (before i w x)).run a with
  | none => exact (lines v m B).zero_mem
  | some c => exact H.poly i hi _ c

theorem constants (j : Fin m) (i : ℕ) (hi : i ∈ R.outside j) (w : Cube T n)
    (a : L w) (t : T) (x : Cube T n) :
    H.predict w a i (setCoord n i t x) j = H.predict w a i x j := by
  rw [predict,predict,fixed]
  unfold lineAt
  cases (trail H.d (orders n i).rest (w,x) (before i w x)).run a with
  | none => rfl
  | some c => exact H.flat j i hi _ c _ _

variable [Fintype T] [∀ x, Fintype (L x)] {k a e : ℝ}

theorem paths (h : Supply L k a e) (ha : 0 ≤ a) (he : e ≤ a)
    (hn : 0 < n) (hk : 1200*(n:ℝ)^3*(B+1)*a < k)
    (hd : ∀ i < n, (𝔼 z : Pair T n, (H.d i z.1 (flip i z).1).loss) ≤ 2*a)
    (hs : ∀ i < n, ∀ j < n, i ≠ j → (𝔼 z, crossGap H.d i j z) ≤ 14*a) :
    Nonempty (Paths R v L (1/(64*(n:ℝ)*(B+1)))) := by
  refine ⟨⟨fun w x => trail H.d (List.range n) (w,x) x,
    fun i j w x => trail H.d ((orders n i).plan j) (w,x) x,
    H.value,H.valid,H.predict,?_,H.reaches,H.prescribed,H.directions,H.constants,
    2*n*a,14*a,?_,?_,(room_for_paths hn ha he hk).trans_le
    (mul_le_mul_of_nonneg_left (mass_bound h) (by positivity))⟩⟩
  · intro i _ w x
    simp only [(orders n i).start]
  · have hp := trail_loss H.d hd (List.range n) (fun _ hi => List.mem_range.mp hi)
    have he (z : Pair T n) : (trail H.d (List.range n) z (travel (List.range n) z).1).loss =
        (trail H.d (List.range n) z z.2).loss :=
      congrArg (fun y => (trail H.d (List.range n) z y).loss) (travel_range z)
    simp only [he,List.length_range] at hp
    rw [← univ_product_univ,expect_product] at hp
    exact hp.trans_eq (by ring)
  intro i _ j _
  have hp := trail_gap H.d ha hs ((orders n i).swap j)
  rw [← univ_product_univ,expect_product] at hp
  exact hp

end Offers
end Transport
#print axioms Transport.Offers.paths
