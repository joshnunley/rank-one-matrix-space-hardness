import ReadAssignment
import ShortStep
open Finset
open scoped Classical BigOperators
noncomputable section
namespace AxisFit
variable {T K I : Type} [Fintype T] [Nonempty T] [Field K] {v : T → K}
  {n m B : ℕ} {C : ClauseSet I} {δ E : ℝ}

theorem miss_image {A D : Type} (h : A → D) (a b : A) : miss (h a) (h b) ≤ miss a b := by
  by_cases he : a = b
  · rw [he]
    simp [miss]
  unfold miss
  rw [if_neg he]
  split <;> norm_num

theorem miss_le (f g : I) : miss f g ≤ 1 := by unfold miss; split <;> norm_num

namespace Reader
variable (R : Reader K C n m B)

/-- What is needed from the transport of one starting occurrence.
The residual condition only concerns the sampled field points. -/
def LocalData (hv : Function.Injective v) (f : Cube T n → Fin m → K) (E δ : ℝ) : Prop :=
  (polynomialAxis hv m B).Test (products hv m B n) f E n ∧
  (∀ j, (𝔼 x, miss (R.residual j (sample v n x) (f x)) 0) ≤ δ) ∧
  (∀ j, ∀ i ∈ R.outside j, ∃ p : Cube T n → K, (∀ a z, p (setCoord n i a z) = p z) ∧
    err (fun x => f x j) p ≤ δ)

def fitCost (T : Type) [Fintype T] (n B : ℕ) (E : ℝ) :=
  4*E + 2*n*(B:ℝ)/Fintype.card T

theorem decode (hv : Function.Injective v) {f : Cube T n → Fin m → K}
    (hd : R.LocalData hv f E δ) (hn : 0 < n)
    (hq : 128*n*(B+1)^2 ≤ Fintype.card T) (he : E ≤ 1/(64*(n:ℝ)*(B+1)))
    (hid : fitCost T n B E + δ + n * ((↑(4*B:ℕ):ℝ)/Fintype.card T) < 1)
    (hblock : 2*(fitCost T n B E + δ) + n * ((B:ℝ)/Fintype.card T) < 1) :
    ∃ x, Satisfies C x := by
  obtain ⟨ht,hr,hi⟩ := hd
  obtain ⟨g,hg,hfit⟩ := fit hv ht hn hq he
  have hc : B+1 ≤ Fintype.card T := le_trans
    (by nlinarith [show 0 < n*(B+1) by positivity,show 0 ≤ n*B^2 by omega]) hq
  choose y hy hy' using extend hv hc hg
  let w : Cube K n → Fin m → K := fun z j => y j z
  have hw (x : Cube T n) : w (sample v n x) = g x := funext fun j => hy' j x
  have hz : err g f ≤ fitCost T n B E := (err_comm _ _).le.trans hfit
  apply R.read w
  · intro j
    apply identity hv (R.low_residual w hy j)
    have hp (x : Cube T n) :
        miss (R.residual j (sample v n x) (w (sample v n x))) 0 ≤
        miss (g x) (f x) + miss (R.residual j (sample v n x) (f x)) 0 := by
      rw [hw]
      exact (miss_triangle _ (R.residual j (sample v n x) (f x)) _).trans
        (add_le_add (miss_image (R.residual j (sample v n x)) _ _) le_rfl)
    have ha := expect_le_expect (s:=univ) fun x _ => hp x
    rw [expect_add_distrib] at ha
    exact lt_of_le_of_lt (add_le_add (ha.trans (add_le_add hz (hr j))) le_rfl) hid
  · intro j i hij
    obtain ⟨p,hp,hcost⟩ := hi j i hij
    apply independent hv (hy j) p i hp
    have h1 : err (fun x => y j (sample v n x)) (fun x => f x j) ≤ err g f := by
      apply expect_le_expect
      intro x _
      change miss (y j (sample v n x)) _ ≤ _
      rw [hy']
      exact miss_image (fun z => z j) (g x) (f x)
    have h2 := (err_triangle (fun x => y j (sample v n x)) (fun x => f x j) p).trans
      (add_le_add (h1.trans hz) hcost)
    linarith only [h2,hblock]

end Reader
end AxisFit

#print axioms AxisFit.Reader.decode
