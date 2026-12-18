import PolynomialSlice
open AxisFit Transport Shortening Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {I T : Type} [Field T] [Fintype I] {b h : ℕ}

def writeRow (h : ℕ) (x : Cube T (3*b)) (f : Poly T (3*b)) (r : Fin (digitsWidth b h)) :=
  (specialize h x f).coeff r

theorem read_row (h : ℕ) (x : Cube T (3*b)) (f : Poly T (3*b)) (hf : f.totalDegree ≤ degree b) :
    unroll T _ (writeRow h x f) = specialize h x f :=
  unroll_array (Nat.lt_succ_of_le (specialized h x f hf))

namespace Address.Witness
variable {E : Address T I b} {F : ClauseSet I} (W : E.Witness F)

def here (h : ℕ) (x : Cube T (3*b)) : Array T b h :=
  fun j k i => if k = 0 ∧ i = 0 then writeRow h x (W.data j) else 0

def along (h : ℕ) (x : Cube T (3*b)) (u : Fin (3*b)) : Array T b h :=
  fun j k i => if i = 0 then writeRow h x (slice (W.data j) u k) else 0

def across (h : ℕ) (x : Cube T (3*b)) (u v : Fin (3*b)) : Array T b h :=
  fun j k i => writeRow h x (slice (slice (W.data j) u k) v i)

theorem at_here (h : ℕ) (x : Cube T (3*b)) :
    pointValue (W.here h x) = specialize h x ∘ W.data := by
  funext j
  rw [pointValue,cell,here,if_pos ⟨rfl,rfl⟩,read_row _ _ _ (W.degree j)]
  rfl

theorem along_padded (h : ℕ) (x : Cube T (3*b)) (u : Fin (3*b)) :
    Padded (W.along h x u) := fun _ _ _ hi => if_neg hi

theorem along_eval (h : ℕ) (x : Cube T (3*b)) (u : Fin (3*b)) (t : T)
    (j : Fin (arity (3*b))) :
    lineValue h (W.along h x u) t j = specialize h (setCoord (3*b) u t x) (W.data j) := by
  rw [← slice_at _ _ _ _ _ (W.degree j)]
  unfold lineValue sectionAt
  apply congrArg (fun f => series f (node h t))
  funext k
  change cell (W.along h x u) j k 0 = _
  rw [cell,along,if_pos rfl]
  exact read_row h x _ ((slice_degree _ _ _).trans (W.degree j))

theorem across_eval (h : ℕ) (x : Cube T (3*b)) (u v : Fin (3*b)) (t r : T)
    (j : Fin (arity (3*b))) :
    planeValue h (W.across h x u v) t r j =
      specialize h (setCoord (3*b) u t (setCoord (3*b) v r x)) (W.data j) := by
  rw [← plane_reverse,← slice_at _ _ _ _ _ (W.degree j)]
  apply congrArg (fun f => series f (node h t))
  funext k
  have hd := (slice_degree (W.data j) u k).trans (W.degree j)
  rw [← slice_at _ _ _ _ _ hd]
  unfold sectionAt
  apply congrArg (fun f => series f (node h r))
  funext l
  change cell (W.across h x u v) j k l = _
  exact read_row h x _ ((slice_degree _ _ _).trans hd)

theorem valid_point (h : ℕ) (x : Cube T (3*b)) : E.rules F h (pt x) (W.here h x) := by
  apply (E.on_point F h x _).mpr
  constructor
  · intro j k i hi
    exact if_neg (fun h => hi.elim (fun hk => hk h.1) (fun hu => hu h.2))
  intro j
  rw [W.at_here]
  have ht := congrArg (specialize h x) (W.equations j)
  rw [E.map_check,map_zero] at ht
  exact ht

theorem valid_line (h : ℕ) (x : Cube T (3*b)) (u : Fin (3*b)) :
    Padded (W.along h x u) ∧ flat h {k | u.val ∈ E.out k} (W.along h x u) := by
  refine ⟨W.along_padded h x u,?_⟩
  intro j hj t r
  rw [W.along_eval,W.along_eval]
  apply W.separate _ _ hj
  intro i hi
  rw [gridPoint,gridPoint,coord_other hi,coord_other hi]

def label (h : ℕ) (z : Site T (3*b)) : Array T b h :=
  match z.val.1 with
  | none => W.here h z.val.2
  | some (i,j) =>
    if i = j then W.along h z.val.2 i else W.across h z.val.2 i j

theorem label_line (h : ℕ) (x : Cube T (3*b)) (i : Fin (3*b)) :
    W.label h (face i i x) = W.along h (eraseTwo i i x) i := by
  simp only [label,line_value i.isLt,if_true]

theorem label_order (h : ℕ) (x : Cube T (3*b)) {i j : Fin (3*b)} (hi : i < j) :
    W.label h (face i j x) = W.across h (eraseTwo i j x) i j := by
  simp only [label,face_value i.isLt j.isLt,min_eq_left hi.le,max_eq_right hi.le,if_neg hi.ne]

theorem all_valid (h : ℕ) (r : Site T (3*b)) : E.rules F h r (W.label h r) := by
  rcases covered r with ⟨x,rfl⟩|⟨i,hi,x,rfl⟩|⟨i,hi,j,hj,hn,x,rfl⟩
  · exact W.valid_point h x
  · rw [W.label_line h x ⟨i,hi⟩]
    exact (E.on_line F h hi x _).mpr (W.valid_line h _ _)
  · exact E.on_plane F h hi hj hn x _

end Address.Witness
end Outer
#print axioms Outer.Address.Witness.across_eval
#print axioms Outer.Address.Witness.all_valid
