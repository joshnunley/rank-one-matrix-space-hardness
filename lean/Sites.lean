import ArrayDigits
open AxisFit Transport Finset
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {T : Type} [Field T] {n : ℕ}

abbrev EdgeId (T : Type) (n : ℕ) := (Fin n × Fin n) × Cube T n
abbrev Raw (T : Type) (n : ℕ) := Option (Fin n × Fin n) × Cube T n

def eraseTwo (i j : ℕ) (z : Cube T n) := setCoord n i 0 (setCoord n j 0 z)

theorem erase_sym (i j : ℕ) (x : Cube T n) : eraseTwo i j x = eraseTwo j i x := by
  by_cases h : i = j
  · rw [h]
  exact set_comm h 0 0 x

def canonical : Raw T n → Raw T n
  | (none,x) => (none,x)
  | (some (i,j),x) => (some (min i j,max i j),eraseTwo i j x)

abbrev Site (T : Type) [Field T] (n : ℕ) := ↥(Set.range (canonical (T:=T) (n:=n)))

def pt (x : Cube T n) : Site T n := ⟨(none,x),(none,x),rfl⟩

def named (i j : Fin n) (x : Cube T n) : Site T n :=
  ⟨canonical (some (i,j),x),(some (i,j),x),rfl⟩

def face (i j : ℕ) (x : Cube T n) : Site T n :=
  if hi : i < n then
    if hj : j < n then named ⟨i,hi⟩ ⟨j,hj⟩ x else pt (Classical.arbitrary _)
  else pt (Classical.arbitrary _)

theorem face_fin (i j : Fin n) (x : Cube T n) : face i j x = named i j x := by
  simp [face]

theorem face_sym (i j : ℕ) (x : Cube T n) : face i j x = face j i x := by
  unfold face
  split_ifs <;> try rfl
  apply Subtype.ext
  simp only [named,canonical,min_comm,max_comm,erase_sym i j]

theorem face_set (i j : ℕ) (x : Cube T n) (a : T) :
    face i j (setCoord n j a x) = face i j x := by
  unfold face
  split_ifs <;> try rfl
  apply Subtype.ext
  simp only [named,canonical,eraseTwo,set_twice]

theorem face_value {i j : ℕ} (hi : i < n) (hj : j < n) (x : Cube T n) :
    (face i j x).val =
    (some (min (⟨i,hi⟩ : Fin n) ⟨j,hj⟩,max (⟨i,hi⟩ : Fin n) ⟨j,hj⟩),eraseTwo i j x) := by
  simp only [face,dif_pos hi,dif_pos hj,named,canonical]

theorem line_value {i : ℕ} (hi : i < n) (x : Cube T n) :
    (face i i x).val = (some (⟨i,hi⟩,⟨i,hi⟩),eraseTwo i i x) := by
  rw [face_value hi hi,min_self,max_self]

theorem covered (s : Site T n) : (∃ x, s = pt x) ∨ (∃ i < n, ∃ x, s = face i i x) ∨
    ∃ i < n, ∃ j < n, i ≠ j ∧ ∃ x, s = face i j x := by
  obtain ⟨⟨_|⟨i,j⟩,x⟩,hx⟩ := s.property
  · exact Or.inl ⟨x,Subtype.ext hx.symm⟩
  have h : s = face i j x := by rw [face_fin]; exact Subtype.ext hx.symm
  by_cases he : i = j
  · subst j
    exact Or.inr (Or.inl ⟨i,i.isLt,x,h⟩)
  · exact Or.inr (Or.inr ⟨i,i.isLt,j,j.isLt,fun h => he (Fin.ext h),x,h⟩)

instance : Nonempty (Site T n) := ⟨pt (Classical.arbitrary _)⟩

variable [Fintype T]
instance : Fintype (Site T n) := Fintype.ofFinite _

omit [Field T] in
theorem cube_size : Fintype.card (Cube T n) = (Fintype.card T)^n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card (T × Cube T n) = _
    rw [Fintype.card_prod,ih,pow_succ',mul_comm]

theorem table_count : (Fintype.card T)^n ≤ Fintype.card (Site T n) ∧
    Fintype.card (Site T n) ≤ (n*n+1) * (Fintype.card T)^n := by
  rw [← cube_size]
  constructor
  · exact Fintype.card_le_of_injective pt fun _ _ h => congrArg (fun s => s.val.2) h
  · have h := Fintype.card_le_of_injective (Subtype.val : Site T n → Raw T n) Subtype.val_injective
    simpa only [Raw,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] using h

omit [Field T] in
theorem edge_count : Fintype.card (EdgeId T n) = n*n*(Fintype.card T)^n := by
  rw [← cube_size]
  simp only [EdgeId,Fintype.card_prod,Fintype.card_fin]

end Outer
#print axioms Outer.covered
#print axioms Outer.table_count
