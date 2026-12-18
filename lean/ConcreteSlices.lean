import OuterSystem
open AxisFit Transport Shortening Polynomial
open scoped Classical
noncomputable section
namespace Outer
variable {T I K : Type} [Field T] [Fintype I] [Field K] {b n m B w h : ℕ}

theorem plane_read (hw : 0 < w) (x : Cube T n) {i j : ℕ}
    (hi : i < n) (hj : j < n) (hn : i ≠ j) (a c : Label T m B w)
    (he : output h (decide (j ≤ i)) (coord n j x) a = input (T:=T) h c) (t : T) (k : Fin m) :
    lineValue h c t k = higher h (face i j x) a (setCoord n i t x) k := by
  have hc := (Outer.compare hw _ _ _ _).mp he
  unfold lineValue sectionAt
  have hu : orient true c k 0 = fun r => sectionAt (decide (j ≤ i)) a k r (node h (coord n j x)) :=
    funext fun r => (hc k r).symm
  rw [hu,higher,face_value hi hj]
  rcases lt_or_gt_of_ne hn with hl|hl
  · have ht : (⟨i,hi⟩ : Fin n) < ⟨j,hj⟩ := hl
    simp only [min_eq_left ht.le,max_eq_right ht.le,coord_set hi,coord_other hn.symm,
      decide_eq_false (not_le.mpr hl)]
    exact plane_reverse _ _ _ _ _
  have ht : (⟨j,hj⟩ : Fin n) < ⟨i,hi⟩ := hl
  simp only [min_eq_right ht.le,max_eq_left ht.le,coord_set hi,coord_other hn.symm,
    decide_eq_true hl.le]
  rfl

namespace Address
variable [Fintype T] (E : Address T I b) (F : ClauseSet I) (hb : 0 < b)
    (hp : 4*digitsWidth b h < Fintype.card T) (φ : T[X] →+* K) (hiφ : Function.Injective φ)

def spec (hiφ : Function.Injective φ) :
    SliceSpec (E.reader F (φ.comp C) hb) (φ ∘ node h) (E.system F h hp).checks where
  pt := pt
  ln i := face i i
  pl := face
  stable i x t := face_set i i x t
  fixed := face_set
  sym := face_sym
  cover := covered
  toPt _ t := output h true t
  toLn i j t := output h (decide (j ≤ i)) t
  ptIn := input (T:=T) (s:=arity (3*b)) (B:=degree b) (w:=digitsWidth b h) h
  lnIn := input (T:=T) (s:=arity (3*b)) (B:=degree b) (w:=digitsWidth b h) h
  lp := E.line_link F hp
  pln := E.plane_link F hp
  point a := φ ∘ pointValue a
  line a t := φ ∘ lineValue h a t
  plane r a x := φ ∘ higher h r a x
  pinj := by
    intro x a ha c hc he
    have hu := ((E.system F h hp).passing _ _).mp ha
    have hv := ((E.system F h hp).passing _ _).mp hc
    have hp1 := ((E.on_point F h x a).mp hu).1
    have hp2 := ((E.on_point F h x c).mp hv).1
    exact padded_inj (Nat.succ_pos _) (fun j k i h => hp1 j k i (.inr h))
      (fun j k i h => hp2 j k i (.inr h)) he
  linj := by
    intro i hi x a ha c hc he
    have hu := ((E.system F h hp).passing _ _).mp ha
    have hv := ((E.system F h hp).passing _ _).mp hc
    exact padded_inj (Nat.succ_pos _) ((E.on_line F h hi x a).mp hu).1
      ((E.on_line F h hi x c).mp hv).1 he
  unique := by
    intro x a ha c hc he
    have hu := ((E.system F h hp).passing _ _).mp ha
    have hv := ((E.system F h hp).passing _ _).mp hc
    exact point_inj ((E.on_point F h x a).mp hu).1 ((E.on_point F h x c).mp hv).1
      (funext fun j => hiφ (congrFun he j))
  valid := by
    intro x a ha j
    have hu := ((E.system F h hp).passing _ _).mp ha
    have ht := congrArg φ (((E.on_point F h x a).mp hu).2 j)
    rw [E.map_check,eval_specialize,map_zero] at ht
    rw [E.residual]
    exact ht
  directions := E.out_lt
  poly := fun _ _ _ a _ => polynomial_line φ h a
  flat := by
    intro j i hi x a ha t u
    have hu := ((E.system F h hp).passing _ _).mp ha
    have hf := ((E.on_line F h (E.out_lt j i hi) x a).mp hu).2
    exact congrArg φ (hf j hi t u)
  read := by
    intro i _ x a c _ _ he
    have ht := (Outer.compare (Nat.succ_pos _) _ _ _ _).mp he
    exact funext fun j => congrArg φ (ht j 0).symm
  restrict := by
    intro i hi j hj hn x p a _ _ he t
    exact funext fun k => congrArg φ (plane_read (Nat.succ_pos _) x hi hj hn p a he t k)

def enc (hiφ : Function.Injective φ) :
    (E.spec F hb hp φ hiφ).Encoding (arity (3*b)*(degree b+1)) (degree b+1) (digitsWidth b h) h where
  lineDigits _ _ _ := digits (Nat.succ_pos _) true _
  planeDigits i _ j _ _ _ := digits (Nat.succ_pos _) (decide (j ≤ i)) _

end Address
end Outer
#print axioms Outer.Address.spec
#print axioms Outer.Address.enc
