import SourceDistance
open Finset AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T : Type} [Nonempty T] {n : ℕ}

def coord : ∀ n, ℕ → Cube T n → T
  | 0, _, _ => Classical.arbitrary T
  | _+1, 0, z => z.1
  | n+1, i+1, z => coord n i z.2

theorem set_coord (i : ℕ) (x : Cube T n) : setCoord n i (coord n i x) x = x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (fun z : Cube T n => (x.1,z)) (ih i x.2)

theorem coord_set {i : ℕ} (hi : i < n) (a : T) (x : Cube T n) :
    coord n i (setCoord n i a x) = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by omega : i < n) x.2

theorem coord_other {i j : ℕ} (h : i ≠ j) (a : T) (x : Cube T n) :
    coord n i (setCoord n j a x) = coord n i x := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases i <;> cases j
    · contradiction
    · rfl
    · rfl
    · exact ih (by omega) x.2

omit [Nonempty T] in
theorem set_comm {i j : ℕ} (h : i ≠ j) (a b : T) (x : Cube T n) :
    setCoord n i a (setCoord n j b x) = setCoord n j b (setCoord n i a x) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases i <;> cases j
    · contradiction
    · rfl
    · rfl
    · exact congrArg (fun z : Cube T n => (x.1,z)) (ih (by omega) x.2)

theorem cube_ext {x y : Cube T n} (h : ∀ i < n, coord n i x = coord n i y) : x = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Prod.ext (h 0 (by omega)) (ih fun i hi => h (i+1) (by omega))

abbrev Pair (T : Type) (n : ℕ) := Cube T n × Cube T n

/-- Keep the displaced symbol so that a partial path acts by a permutation. -/
def flip (i : ℕ) (z : Pair T n) : Pair T n :=
  (setCoord n i (coord n i z.2) z.1, setCoord n i (coord n i z.1) z.2)

theorem flip_twice (i : ℕ) (z : Pair T n) : flip i (flip i z) = z := by
  by_cases hi : i < n
  · simp only [flip, coord_set hi, set_twice, set_coord, Prod.mk.eta]
  have he (x : Cube T n) (a : T) : setCoord n i a x = x := by
    exact cube_ext fun j hj => coord_other (by omega) a x
  simp only [flip,he,Prod.mk.eta]

theorem flip_comm {i j : ℕ} (h : i ≠ j) (z : Pair T n) :
    flip i (flip j z) = flip j (flip i z) := by
  simp only [flip,coord_other h,coord_other h.symm,set_comm h]

def travel : List ℕ → Pair T n → Pair T n
  | [], z => z
  | i :: l, z => travel l (flip i z)

theorem travel_append (l r : List ℕ) (z : Pair T n) :
    travel (l ++ r) z = travel r (travel l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => exact ih (flip i z)

theorem travel_coord (l : List ℕ) (hl : l.Nodup) (z : Pair T n) (i : ℕ) (hi : i < n) :
    coord n i (travel l z).1 = if i ∈ l then coord n i z.2 else coord n i z.1 := by
  induction l generalizing z with
  | nil => simp [travel]
  | cons j l ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp hl
    rw [travel, ih hs]
    by_cases he : i = j
    · subst j
      simp [hj,flip,coord_set hi]
    · simp [he,flip,coord_other he]

theorem travel_range (z : Pair T n) : (travel (List.range n) z).1 = z.2 := by
  apply cube_ext
  intro i hi
  rw [travel_coord _ List.nodup_range _ _ hi,if_pos (List.mem_range.mpr hi)]

variable [Fintype T]

theorem flip_avg (i : ℕ) (f : Pair T n → ℝ) :
    (𝔼 z, f (flip i z)) = 𝔼 z, f z := by
  exact Fintype.expect_equiv ⟨flip i,flip i,flip_twice i,flip_twice i⟩ _ _ (fun _ => rfl)

theorem travel_avg (l : List ℕ) (f : Pair T n → ℝ) :
    (𝔼 z, f (travel l z)) = 𝔼 z, f z := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (flip_avg i (fun z => f (travel l z))).trans ih

end Transport

#print axioms Transport.travel_range
#print axioms Transport.travel_avg
