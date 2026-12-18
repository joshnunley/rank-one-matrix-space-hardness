import PointChecks
open AxisFit Transport Shortening Finset Polynomial Module TableCode
open scoped Classical BigOperators
noncomputable section
namespace Outer

def degree (b : ℕ) := 6*b*b
def digitsWidth (b h : ℕ) := degree b * h + 1
def size (b h : ℕ) := arity (3*b) * ((degree b+1) * ((degree b+1)*digitsWidth b h))
def tests (b h p : ℕ) := size b h + 11*p
abbrev Array (T : Type) (b h : ℕ) :=
  Label T (arity (3*b)) (degree b) (digitsWidth b h)
abbrev Image (T : Type) (b h : ℕ) :=
  Output T (arity (3*b)) (degree b) (digitsWidth b h) h

variable {T I K : Type} [Field T] [Fintype I] [Field K] {b n h : ℕ}

def loc (e : EdgeId T n) (side : Bool) : Site T n :=
  if side then
    if e.1.1 = e.1.2 then pt e.2 else face e.1.1 e.1.1 e.2
  else face e.1.1 e.1.2 e.2

def project (b h : ℕ) (e : EdgeId T (3*b)) (side : Bool) :
    Array T b h →ₗ[T] Image T b h :=
  if side then input h
  else output h (decide (e.1.2 ≤ e.1.1)) (coord (3*b) e.1.2 e.2)

def higher (h : ℕ) (r : Site T n) (a : Label T n' B w) (x : Cube T n) (k : Fin n') :=
  match r.val.1 with
  | none => 0
  | some (i,j) => planeValue h a (coord n i x) (coord n j x) k

namespace Address
variable (E : Address T I b) (F : ClauseSet I)

def rules (h : ℕ) (r : Site T (3*b)) (a : Array T b h) :=
  match r.val.1 with
  | none => SparsePoint a ∧ E.pointPass F h r.val.2 a
  | some (i,j) => if i = j then Padded a ∧ flat h {k | i.val ∈ E.out k} a else True

theorem on_point (h : ℕ) (x : Cube T (3*b)) (a : Array T b h) :
    E.rules F h (pt x) a ↔ SparsePoint a ∧ E.pointPass F h x a := Iff.rfl

theorem on_line (h : ℕ) {i : ℕ} (hi : i < 3*b) (x : Cube T (3*b)) (a : Array T b h) :
    E.rules F h (face i i x) a ↔ Padded a ∧ flat h {k | i ∈ E.out k} a := by
  simp only [rules,line_value hi,if_true]

theorem on_plane (h : ℕ) {i j : ℕ} (hi : i < 3*b) (hj : j < 3*b) (hn : i ≠ j)
    (x : Cube T (3*b)) (a : Array T b h) : E.rules F h (face i j x) a := by
  have h0 : (⟨i,hi⟩ : Fin (3*b)) ≠ ⟨j,hj⟩ := fun h => hn (congrArg Fin.val h)
  have he : min (⟨i,hi⟩ : Fin (3*b)) ⟨j,hj⟩ ≠ max (⟨i,hi⟩ : Fin (3*b)) ⟨j,hj⟩ := by
    rcases lt_or_gt_of_ne h0 with hl|hl
    · rwa [min_eq_left hl.le,max_eq_right hl.le]
    rw [min_eq_right hl.le,max_eq_left hl.le]
    exact h0.symm
  simp only [rules,face_value hi hj,if_neg he]

variable [Fintype T]

theorem small_rules (h : ℕ) (hp : 4*digitsWidth b h < Fintype.card T) (r : Site T (3*b)) :
    LocalTests T (tests b h (Fintype.card T)) (E.rules F h r) := by
  have hs : finrank T (Array T b h) = Outer.size b h := label_dim
  rcases covered r with ⟨x,rfl⟩|⟨i,hi,x,rfl⟩|⟨i,hi,j,hj,hn,x,rfl⟩
  · have h1 := linear_tests (pointSpace T (arity (3*b)) (degree b) (digitsWidth b h))
    rw [hs] at h1
    exact together h1 (E.point_tests F h x (Nat.succ_pos _) (Nat.le_succ _) hp)
  · have h1 := linear_tests (lineSpace T (degree b) (digitsWidth b h) h
      {k : Fin (arity (3*b)) | i ∈ E.out k})
    rw [hs] at h1
    have he : E.rules F h (face i i x) = fun a =>
        (Padded a ∧ flat h {k | i ∈ E.out k} a) ∧ True :=
      by
        funext a
        exact propext ((E.on_line F h hi x a).trans ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩)
    rw [he]
    exact together h1 (vacant _ _ _)
  · have he : E.rules F h (face i j x) = fun _ => True :=
      funext fun a => propext (iff_true_intro (E.on_plane F h hi hj hn x a))
    rw [he]
    exact vacant _ _ _

def system (h : ℕ) (hp : 4*digitsWidth b h < Fintype.card T) :
    LocalSystem T (Site T (3*b)) (Array T b h) (EdgeId T (3*b)) (Image T b h)
      (tests b h (Fintype.card T)) where
  loc := loc
  output := project b h
  valid := E.rules F h
  tests := E.small_rules F h hp

variable (hp : 4*digitsWidth b h < Fintype.card T)

theorem line_link (i : ℕ) (hi : i < 3*b) (x : Cube T (3*b)) :
    Link (E.system F h hp).checks (face i i x) (pt x)
      (output h true (coord (3*b) i x)) (input (T:=T) (s:=arity (3*b)) (B:=degree b) (w:=digitsWidth b h) h) := by
  refine ⟨((⟨i,hi⟩,⟨i,hi⟩),x),rfl,?_,id,?_,rfl⟩
  · simp [LocalSystem.checks,system,loc]
  · simp [LocalSystem.checks,system,project]

theorem plane_link (i : ℕ) (hi : i < 3*b) (j : ℕ) (hj : j < 3*b)
    (hn : i ≠ j) (x : Cube T (3*b)) :
    Link (E.system F h hp).checks (face i j x) (face i i x)
      (output h (decide (j ≤ i)) (coord (3*b) j x)) (input (T:=T) (s:=arity (3*b)) (B:=degree b) (w:=digitsWidth b h) h) := by
  refine ⟨((⟨i,hi⟩,⟨j,hj⟩),x),rfl,?_,id,?_,rfl⟩
  · have h0 : (⟨i,hi⟩ : Fin (3*b)) ≠ ⟨j,hj⟩ := fun h => hn (congrArg Fin.val h)
    simp only [LocalSystem.checks,system,loc,if_true,if_neg h0]
  · rfl

end Address
end Outer
#print axioms Outer.Address.system
#print axioms Outer.Address.plane_link
