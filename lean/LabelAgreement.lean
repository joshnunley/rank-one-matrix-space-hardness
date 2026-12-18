import WriteLabels
open AxisFit Transport Shortening Polynomial TableCode
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {T I : Type} [Field T] [Fintype T] [Fintype I] {b h m : ℕ}

theorem agree_coeff {f g : Fin m → T[X]} (hh : 0 < h) (hm : 0 < m)
    (hp : m ≤ Fintype.card T) (he : ∀ t, series f (node h t) = series g (node h t)) : f = g := by
  let φ := algebraMap T[X] (RatFunc T)
  have hi : Function.Injective φ := RatFunc.algebraMap_injective _
  have hu : φ ∘ f = φ ∘ g := by
    apply series_inj hm (φ ∘ node h) (hi.comp (node_inj hh)) hp
    intro a
    simpa only [map_series,Function.comp_apply] using congrArg φ (he a)
  exact funext fun i => hi (congrFun hu i)

omit [Fintype T] in
theorem restore_axes {n i j : ℕ} (hn : i ≠ j) (x : Cube T n) (a : T) :
    setCoord n i a (setCoord n j (coord n j x) (eraseTwo i j x)) = setCoord n i a x := by
  rw [eraseTwo,set_comm hn.symm,set_twice,set_twice,set_coord]

namespace Address.Witness
variable {E : Address T I b} {F : ClauseSet I} (W : E.Witness F)

omit [Fintype T] in
theorem line_at (h : ℕ) (x : Cube T (3*b)) (i : Fin (3*b)) (t : T)
    (a : Fin (arity (3*b))) :
    lineValue h (W.label h (face i i x)) t a =
      specialize h (setCoord (3*b) i t x) (W.data a) := by
  rw [W.label_line,W.along_eval,eraseTwo,set_twice,set_twice]

omit [Fintype T] in
theorem point_agree (h : ℕ) (x : Cube T (3*b)) (i : Fin (3*b)) :
    output h true (coord (3*b) i x) (W.label h (face i i x)) =
      input (T:=T) h (W.label h (pt x)) := by
  apply (Outer.compare (Nat.succ_pos _) _ _ _ _).mpr
  intro a k
  by_cases hk : k = 0
  · subst k
    change lineValue h (W.label h (face i i x)) (coord (3*b) i x) a =
      pointValue (W.here h x) a
    rw [W.line_at,set_coord,W.at_here]
    rfl
  rw [W.label_line]
  change sectionAt _ _ _ _ _ = cell (W.here h x) a k 0
  simp [sectionAt,series,orient,cell,along,here,hk]
  apply Finset.sum_eq_zero
  intro i _
  exact mul_eq_zero_of_left (map_zero (unroll T _)) _

theorem plane_agree (hh : 0 < h) (hp : Outer.degree b + 1 ≤ Fintype.card T)
    (x : Cube T (3*b)) (i j : Fin (3*b)) (hn : i ≠ j) :
    output h (decide (j ≤ i)) (coord (3*b) j x) (W.label h (face i j x)) =
      input (T:=T) h (W.label h (face i i x)) := by
  apply (Outer.compare (Nat.succ_pos _) _ _ _ _).mpr
  intro a
  apply congrFun
  apply agree_coeff hh (Nat.succ_pos _) hp
  intro t
  change series (fun k => sectionAt (decide (j ≤ i)) (W.label h (face i j x)) a k
    (node h (coord (3*b) j x))) (node h t) =
      lineValue h (W.label h (face i i x)) t a
  rw [W.line_at]
  have hne : i.val ≠ j.val := fun he => hn (Fin.ext he)
  rcases lt_or_gt_of_ne hn with hl|hl
  · rw [decide_eq_false (not_le.mpr hl),W.label_order h x hl,plane_reverse,W.across_eval,
      restore_axes hne]
  rw [decide_eq_true hl.le,face_sym,W.label_order h x hl]
  change planeValue h (W.across h (eraseTwo j i x) j i) (coord (3*b) j x) t a = _
  rw [W.across_eval,set_comm hne.symm,erase_sym j.val i.val,restore_axes hne]

theorem consistent (hh : 0 < h) (hs : Outer.degree b + 1 ≤ Fintype.card T)
    (hp : 4*digitsWidth b h < Fintype.card T) :
    Consistent (E.system F h hp).checks (W.label h) := by
  refine ⟨fun i => ((E.system F h hp).passing _ _).mpr (W.all_valid _ _),?_⟩
  rintro ⟨⟨i,j⟩,x⟩
  by_cases he : i = j
  · subst j
    simpa only [LocalSystem.checks,system,project,loc,Bool.false_eq_true,if_false,if_true,
      decide_eq_true (le_refl i)] using W.point_agree h x i
  simpa only [LocalSystem.checks,system,project,loc,Bool.false_eq_true,if_false,if_true,
    if_neg he] using W.plane_agree hh hs x i j he

end Address.Witness
end Outer
#print axioms Outer.agree_coeff
#print axioms Outer.Address.Witness.consistent
