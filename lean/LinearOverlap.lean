import LinearUpdates
open Module
open scoped Classical
noncomputable section
namespace Shortening
variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A]

/-- Project to a complement. The common output can use the very
same number of coordinates as either short input. -/
theorem project_out (W : Submodule K A) :
    ∃ p : A →ₗ[K] A, ∀ x, p x = 0 ↔ x ∈ W := by
  obtain ⟨s,hs⟩ := (LinearMap.id : W →ₗ[K] W).exists_extend
  refine ⟨LinearMap.id - W.subtype.comp s,fun x => ?_⟩
  rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,sub_eq_zero]
  constructor
  · intro h
    exact h.symm ▸ (s x).property
  · intro hx
    have he : s x = ⟨x,hx⟩ := LinearMap.congr_fun hs (⟨x,hx⟩ : W)
    rw [he]
    rfl

theorem lift_image (g : V →ₗ[K] A) : ∃ r : A →ₗ[K] V, ∀ x, g (r (g x)) = g x := by
  have h : Function.Surjective g.rangeRestrict := by
    rintro ⟨a,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  obtain ⟨r,hr⟩ := s.exists_extend
  refine ⟨r,fun x => ?_⟩
  have he : r (g x) = s (g.rangeRestrict x) := LinearMap.congr_fun hr (g.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict x))

structure Overlap (f g : V →ₗ[K] A) where
  left : A →ₗ[K] A
  right : A →ₗ[K] A
  exactness : ∀ x y, left (f x) = right (g y) ↔ ∃ z, f z = f x ∧ g z = g y

theorem overlap_exists (f g : V →ₗ[K] A) : Nonempty (Overlap f g) := by
  obtain ⟨r,hr⟩ := lift_image g
  obtain ⟨p,hp⟩ := project_out ((LinearMap.ker g).map f)
  have he (x y : V) : p (f x) = p (f y) ↔ ∃ w, g w = 0 ∧ f w = f x - f y := by
    rw [← sub_eq_zero,← map_sub,hp]
    exact Submodule.mem_map
  refine ⟨⟨p,p.comp (f.comp r),fun x y => ?_⟩⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he]
  constructor
  · rintro ⟨w,hw,hf⟩
    exact ⟨w + r (g y),by rw [map_add,hf,sub_add_cancel],
      by rw [map_add,hw,zero_add,hr]⟩
  · rintro ⟨z,hz,hg⟩
    exact ⟨z-r (g y),by rw [map_sub,hg,hr,sub_self],by rw [map_sub,hz]⟩

def overlap (f g : V →ₗ[K] A) : Overlap f g := Classical.choice (overlap_exists f g)

namespace Overlap
variable {f g : V →ₗ[K] A} (D : Overlap f g)

theorem agree (x : V) : D.left (f x) = D.right (g x) := (D.exactness x x).mpr ⟨x,rfl,rfl⟩

def decode (a : A) : Set V := {z | D.left (f z) = a}

theorem decode_left (x : V) :
    D.decode (D.left (f x)) = {z | ∃ w, f w = f x ∧ g w = g z} := by
  ext z
  change D.left (f z) = D.left (f x) ↔ _
  rw [D.agree z,eq_comm]
  exact D.exactness _ _

theorem decode_right (y : V) :
    D.decode (D.right (g y)) = {z | ∃ w, g w = g y ∧ f w = f z} := by
  ext z
  change D.left (f z) = D.right (g y) ↔ _
  rw [D.exactness]
  exact ⟨fun ⟨w,h,k⟩ => ⟨w,k,h⟩,fun ⟨w,h,k⟩ => ⟨w,k,h⟩⟩

end Overlap
end Shortening
#print axioms Shortening.overlap_exists
#print axioms Shortening.Overlap.decode_left
#print axioms Shortening.Overlap.decode_right
