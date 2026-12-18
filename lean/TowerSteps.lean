import RankPenalty
open Module
namespace Outer.Penalty
variable {F : Type} [Field F]

/-- Start in a fixed odd field, also after the first doubling. -/
theorem initial_odd [Finite F] (h : ringChar F ≠ 2) :
    ∃ t : F, ∀ x : F, x^2 ≠ t := by
  obtain ⟨t,ht⟩ := FiniteField.exists_nonsquare h
  exact ⟨t,fun x he => ht ⟨x,by rw [← he,sq]⟩⟩

/-- If i² = -1 and t is nonsquare, the adjoined root of X² - t
is still nonsquare in the quadratic extension, in coordinates. -/
theorem carry_odd {i t : F} (hi : i^2 = -1) (ht : ∀ z : F, z^2 ≠ t) (x y : F) :
    ¬ (x^2+t*y^2 = 0 ∧ 2*x*y = 1) := by
  rintro ⟨h0,h1⟩
  have hy : y ≠ 0 := by intro h; rw [h,mul_zero] at h1; exact zero_ne_one h1
  apply ht (i*x/y)
  rw [div_pow,mul_pow,hi]
  apply (div_eq_iff (pow_ne_zero _ hy)).mpr
  linear_combination -h0

/-- In characteristic two, some basis vector is outside the range
of X² + X. Linear elimination suffices to find such a vector. -/
theorem quadratic_even [Finite F] [CharP F 2] [Module (ZMod 2) F]
    {ι : Type} (b : Basis ι (ZMod 2) F) :
    ∃ i, ∀ x : F, x^2+x ≠ b i := by
  have hz : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  let L : F →ₗ[ZMod 2] F := {
    toFun x := x^2+x
    map_add' := by intro x y; rw [add_sq,hz]; ring
    map_smul' := by
      intro c x
      have h : c = 0 ∨ c = 1 := by revert c;decide
      rcases h with rfl|rfl <;> simp }
  by_contra! h
  have ht : LinearMap.range L = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have hinj := (Finite.injective_iff_surjective (f:=L)).mpr
    (LinearMap.range_eq_top.mp ht)
  exact zero_ne_one (hinj (show L 0 = L 1 by
    change (0:F)^2+0 = 1^2+1
    simpa [one_add_one_eq_two] using hz.symm))

end Outer.Penalty
#print axioms Outer.Penalty.initial_odd
#print axioms Outer.Penalty.carry_odd
#print axioms Outer.Penalty.quadratic_even
