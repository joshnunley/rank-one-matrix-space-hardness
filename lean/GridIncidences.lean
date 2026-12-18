import LastLine
open Finset AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
open Move

structure Connection (A B : Type) where
  down : Move A B
  up : Move B A
  rev : ∀ a b, down.run a = some b ↔ up.run b = some a

variable {T I K W : Type} {n m B : ℕ}

structure GridLine (L : Cube T n → Type) (W : Type) where
  A : Type
  fin : Fintype A
  edge : ∀ x, Connection A (L x)
  value : A → T → W

attribute [instance] GridLine.fin

structure GridPlane {L : Cube T n → Type} (line : ℕ → Cube T n → GridLine L W) where
  P : Type
  fin : Fintype P
  edge : ∀ i x, Connection P (line i x).A
  value : P → Cube T n → W

attribute [instance] GridPlane.fin

variable [Nonempty T] [Field K] {C : ClauseSet I}

/-- The local conditions only refer to a point and its incident
slices. Repeated names of the same slice denote identical data. -/
structure Incidences (R : Reader K C n m B) (v : T → K) (L : Cube T n → Type) where
  point : ∀ x, L x ↪ (Fin m → K)
  line : ℕ → Cube T n → GridLine L (Fin m → K)
  plane : ℕ → ℕ → Cube T n → GridPlane line
  stable : ∀ i x t, line i (setCoord n i t x) = line i x
  fixed : ∀ i j x t, plane i j (setCoord n j t x) = plane i j x
  sym : ∀ i j x, plane i j x = plane j i x
  valid : ∀ x y j, R.residual j (sample v n x) (point x y) = 0
  directions : ∀ j, ∀ i ∈ R.outside j, i < n
  poly : ∀ i < n, ∀ x a, (line i x).value a ∈ lines v m B
  flat : ∀ j, ∀ i ∈ R.outside j, ∀ x a t u, (line i x).value a t j = (line i x).value a u j
  read : ∀ i < n, ∀ x y, setCoord n i (coord n i y) x = y → ∀ a b,
    ((line i x).edge y).down.run a = some b → point y b = (line i x).value a (coord n i y)
  restrict : ∀ i < n, ∀ j < n, i ≠ j → ∀ x y, setCoord n i (coord n i y) x = y →
    ∀ p a, ((plane i j x).edge i x).down.run p = some a →
    (line i x).value a (coord n i y) = (plane i j x).value p y

namespace Incidences
variable {L : Cube T n → Type} {R : Reader K C n m B} {v : T → K}
    (H : Incidences R v L)

def jump (i : ℕ) (x y : Cube T n) : Move (L x) (L y) :=
  ((H.line i x).edge x).up ≫ₘ ((H.line i x).edge y).down

def offers : Offers R v L where
  d := H.jump
  value := fun x => H.point x
  valid := H.valid
  directions := H.directions
  give := fun i x a => (((H.line i x).edge x).up.run a).elim 0 (H.line i x).value
  poly := by
    intro i hi x a
    cases ((H.line i x).edge x).up.run a with
    | none => exact (lines v m B).zero_mem
    | some u => exact H.poly _ hi x u
  flat := by
    intro j i hi x a t u
    cases ((H.line i x).edge x).up.run a with
    | none => rfl
    | some z => exact H.flat _ _ hi x z t u
  agree := by
    intro i hi x y a b he h
    cases hg : ((H.line i x).edge x).up.run a with
    | none => simp [jump,thenDo,hg] at h
    | some z => exact (H.read i hi x y he z b (by simpa [jump,thenDo,hg] using h)).symm

theorem project {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j)
    {x y : Cube T n} (he : setCoord n i (coord n i y) x = y)
    (P : GridPlane H.line) (hp : P = H.plane i j x)
    (p : P.P) (a : (H.line i x).A) (b : L y)
    (h1 : (P.edge i x).down.run p = some a)
    (h2 : ((H.line i x).edge y).down.run a = some b) : H.point y b = P.value p y := by
  subst P
  exact (H.read i hi x y he a b h2).trans (H.restrict i hi j hj hne x y he p a h1)

def border {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j)
    {x y : Cube T n} (he : setCoord n i (coord n i y) x = y)
    (P : GridPlane H.line) (hp : P = H.plane i j x) :
    Side P.P (L x) (L y) (Fin m → K) (H.point x) (H.point y)
      (fun p => P.value p x) (fun p => P.value p y) where
  L := (H.line i x).A
  finite := (H.line i x).fin
  line := (P.edge i x).down
  plane := (P.edge i x).up
  start := ((H.line i x).edge x).down
  back := ((H.line i x).edge x).up
  finish := ((H.line i x).edge y).down
  revPlane := (P.edge i x).rev
  revStart := ((H.line i x).edge x).rev
  atStart := H.project hi hj hne (set_coord i x) P hp
  atEnd := H.project hi hj hne he P hp

def planeDown (i j : ℕ) (x : Cube T n) := ((H.plane i j x).edge i x).down.loss
def planeUp (i j : ℕ) (x : Cube T n) := ((H.plane i j x).edge i x).up.loss
def lineDown (i : ℕ) (x : Cube T n) := ((H.line i x).edge x).down.loss

def toll (i j : ℕ) (x y : Cube T n) :=
  H.planeDown i j x + (H.lineDown i x + H.lineDown i y)

theorem border_cost {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j)
    {x y : Cube T n} (he : setCoord n i (coord n i y) x = y)
    (P : GridPlane H.line) (hp : P = H.plane i j x) :
    (H.border hi hj hne he P hp).charge = H.toll i j x y := by
  subst P
  have hs : H.line i y = H.line i x := he ▸ H.stable i x (coord n i y)
  have hm : H.lineDown i y = ((H.line i x).edge y).down.loss :=
    congrArg (fun u : GridLine L (Fin m → K) => (u.edge y).down.loss) hs
  rw [toll,hm]
  rfl

variable [∀ x, Fintype (L x)]

def lineUp (i : ℕ) (x : Cube T n) := ((H.line i x).edge x).up.loss

theorem jump_loss (i : ℕ) {x y : Cube T n} (he : setCoord n i (coord n i y) x = y) :
    (H.jump i x y).loss ≤ H.lineUp i x + H.lineDown i y := by
  have hs : H.line i y = H.line i x := he ▸ H.stable i x (coord n i y)
  have hm : H.lineDown i y = ((H.line i x).edge y).down.loss :=
    congrArg (fun u : GridLine L (Fin m → K) => (u.edge y).down.loss) hs
  rw [hm]
  exact loss_comp _ _

theorem cost_square {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (x u v' y : Cube T n)
    (hu : setCoord n i (coord n i u) x = u) (hv : setCoord n j (coord n j v') x = v')
    (hy : setCoord n j (coord n j y) u = y) (hz : setCoord n i (coord n i y) v' = y) :
    (H.jump i x u ≫ₘ H.jump j u y).gap (H.jump j x v' ≫ₘ H.jump i v' y) ≤
      H.lineUp i x + H.planeUp i j x + ((H.toll i j x u + H.toll j i u y) +
      (H.toll j i x v' + H.toll i j v' y)) := by
  let P := H.plane i j x
  have pu : P = H.plane j i u := by
    rw [← hu,H.fixed]; exact H.sym i j x
  have pv : P = H.plane i j v' := by
    rw [← hv,H.fixed]
  have hb := square (H.point x).injective (H.point y).injective (H.point u).injective
    (H.point v').injective (H.border hi hj hne hu P rfl)
    (H.border hj hi hne.symm hy P pu) (H.border hj hi hne.symm hv P (H.sym i j x))
    (H.border hi hj hne hz P pv) (stay _) (stay _)
  simp only [stay_left,stay_right,border_cost] at hb
  exact hb

end Incidences
end Transport
#print axioms Transport.Incidences.offers
#print axioms Transport.Incidences.cost_square
