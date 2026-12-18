import WireMatching
open Finset WeightedTables Shortening TableCode AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T K U I A J D F : Type} [Nonempty T] [Field K] {C : ClauseSet U} {n m B : ℕ}
    {R : Reader K C n m B} {v : T → K} {H : Checks I A J D}

/-- A static description of a circuit system. All semantic requirements
are on individual passing wire vectors. The parent output can be read
on the shared comparison alphabet D. -/
structure SliceSpec (R : Reader K C n m B) (v : T → K) (H : Checks I A J D) where
  pt : Cube T n → I
  ln : ℕ → Cube T n → I
  pl : ℕ → ℕ → Cube T n → I
  stable : ∀ i x t, ln i (setCoord n i t x) = ln i x
  fixed : ∀ i j x t, pl i j (setCoord n j t x) = pl i j x
  sym : ∀ i j x, pl i j x = pl j i x
  cover : ∀ u, (∃ x, u = pt x) ∨ (∃ i < n, ∃ x, u = ln i x) ∨
    ∃ i < n, ∃ j < n, i ≠ j ∧ ∃ x, u = pl i j x
  toPt : ℕ → T → A → D
  toLn : ℕ → ℕ → T → A → D
  ptIn : A → D
  lnIn : A → D
  lp : ∀ i < n, ∀ x, Link H (ln i x) (pt x) (toPt i (coord n i x)) ptIn
  pln : ∀ i < n, ∀ j < n, i ≠ j → ∀ x,
    Link H (pl i j x) (ln i x) (toLn i j (coord n j x)) lnIn
  point : A → Fin m → K
  line : A → T → Fin m → K
  plane : I → A → Cube T n → Fin m → K
  pinj : ∀ x, Set.InjOn ptIn {a | H.allowed (pt x) a}
  linj : ∀ i < n, ∀ x, Set.InjOn lnIn {a | H.allowed (ln i x) a}
  unique : ∀ x, Set.InjOn point {a | H.allowed (pt x) a}
  valid : ∀ x a, H.allowed (pt x) a → ∀ j, R.residual j (sample v n x) (point a) = 0
  directions : ∀ j, ∀ i ∈ R.outside j, i < n
  poly : ∀ i < n, ∀ x a, H.allowed (ln i x) a → line a ∈ lines v m B
  flat : ∀ j, ∀ i ∈ R.outside j, ∀ x a, H.allowed (ln i x) a →
    ∀ t u, line a t j = line a u j
  read : ∀ i < n, ∀ x a b, H.allowed (ln i x) a → H.allowed (pt x) b →
    toPt i (coord n i x) a = ptIn b → point b = line a (coord n i x)
  restrict : ∀ i < n, ∀ j < n, i ≠ j → ∀ x p a, H.allowed (pl i j x) p →
    H.allowed (ln i x) a → toLn i j (coord n j x) p = lnIn a →
    ∀ t, line a t = plane (pl i j x) p (setCoord n i t x)

def other (i j k : ℕ) := if k = i then j else if k = j then i else k

theorem other_sym (i j : ℕ) : other i j = other j i := by
  funext k
  unfold other
  split_ifs <;> omega

namespace SliceSpec
variable [Field F] [Fintype A] [Fintype D] (S : SliceSpec R v H)
    (y : I → A → F)

abbrev labels (x : Cube T n) := Mark (y (S.pt x))

def mkLine (i : ℕ) (u : I) : GridLine (S.labels y) (Fin m → K) where
  A := Mark (y u)
  fin := inferInstance
  edge x := wire (S.toPt i (coord n i x)) S.ptIn (y u) (y (S.pt x))
  value a := S.line a.val

def allLines (i : ℕ) (x : Cube T n) := S.mkLine y i (S.ln i x)

def mkPlane (f : ℕ → ℕ) (u : I) : GridPlane (S.allLines y) where
  P := Mark (y u)
  fin := inferInstance
  edge i x := wire (S.toLn i (f i) (coord n (f i) x)) S.lnIn (y u) (y (S.ln i x))
  value p := S.plane u p.val

def grid (hy : ∀ u, ∀ a ∈ supp (y u), H.allowed u a) : Incidences R v (S.labels y) where
  point x := ⟨fun a => S.point a.val, fun a b he => Subtype.ext
    (S.unique x (hy _ _ a.property) (hy _ _ b.property) he)⟩
  line := S.allLines y
  plane i j x := S.mkPlane y (other i j) (S.pl i j x)
  stable := by intro i x t; unfold allLines; rw [S.stable]
  fixed := by intro i j x t; rw [S.fixed]
  sym := by intro i j x; rw [other_sym i j,S.sym i j x]
  valid := fun x a => S.valid x _ (hy _ _ a.property)
  directions := S.directions
  poly := fun i hi x a => S.poly i hi x a.val (hy _ _ a.property)
  flat := fun j i hi x a => S.flat j i hi x a.val (hy _ _ a.property)
  read := by
    intro i hi x z he a b h
    have hs : S.ln i z = S.ln i x := he ▸ S.stable i x (coord n i z)
    exact S.read i hi z a.val b.val (by rw [hs]; exact hy _ _ a.property)
      (hy _ _ b.property) (wired_eq h)
  restrict := by
    intro i hi j hj hn x z he p a h
    have hc : S.toLn i (other i j i) (coord n (other i j i) x) p.val = S.lnIn a.val :=
      wired_eq h
    simp only [other,if_true] at hc
    have ht := S.restrict i hi j hj hn x p.val a.val (hy _ _ p.property)
      (hy _ _ a.property) hc (coord n i z)
    rw [he] at ht
    exact ht

theorem large (hy : ∀ u, ∀ a ∈ supp (y u), H.allowed u a)
    {k : ℝ} (hk : ∃ u, k ≤ ((supp (y u)).card : ℝ)) : (S.grid y hy).Large k := by
  obtain ⟨u,hu⟩ := hk
  have hf : k ≤ (Fintype.card (Mark (y u)) : ℝ) := by simpa only [Mark,Fintype.card_coe] using hu
  rcases S.cover u with ⟨x,rfl⟩|⟨i,hi,x,rfl⟩|⟨i,hi,j,hj,hn,x,rfl⟩
  · exact Or.inl ⟨x,hf⟩
  · exact Or.inr (Or.inl ⟨i,hi,x,hf⟩)
  · exact Or.inr (Or.inr ⟨i,hi,j,hj,hn,x,hf⟩)

end SliceSpec
end Transport
#print axioms Transport.SliceSpec.grid
#print axioms Transport.SliceSpec.large
