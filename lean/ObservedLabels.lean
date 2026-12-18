import TrimMap
open Module Polynomial
open scoped Classical
noncomputable section
namespace Shortening
variable {K V U G : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [AddCommGroup G] [Module K G] {d t : ℕ}

namespace Observation
variable (E : Observation K V U d t) (g : V →ₗ[K] G)

def family : Polar.Family K V G d t where
  enc := E.enc.toAddMonoidHom
  inj := E.inj
  small := E.small
  tag := g.toAddMonoidHom

def read (i : K) : V →ₗ[K] U × G := (E.see i).prod g

theorem eq_read (i : K) (x y : V) :
    E.read g i x = E.read g i y ↔ (E.family g).see i x = (E.family g).see i y := by
  rw [Polar.Family.seen]
  change (E.see i x,g x) = (E.see i y,g y) ↔ g x = g y ∧ _
  rw [Prod.mk.injEq,E.same,and_comm]
  rfl

def representative (i : K) (a : (E.family g).Label i) : V :=
  Classical.choose ((E.family g).onto a)

theorem represented (i : K) (a : (E.family g).Label i) :
    (E.family g).see i (E.representative g i a) = a :=
  Classical.choose_spec ((E.family g).onto a)

def pad (i : K) : (E.family g).Label i ↪ U × G where
  toFun a := E.read g i (E.representative g i a)
  inj' := by
    intro a b h
    simpa only [represented] using (E.eq_read g i _ _).mp h

theorem pad_see (i : K) (x : V) : E.pad g i ((E.family g).see i x) = E.read g i x :=
  (E.eq_read g i _ _).mpr (E.represented g i _)

theorem pad_range (i : K) : Set.range (E.pad g i) = Set.range (E.read g i) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,E.pad_see g i x⟩

/-- Even a dependent tag uses just dim G scalar forms for validity. -/
theorem pad_small (i : K) :
    ∃ (u : U × G →ₗ[K] G) (P : G → Prop),
      (fun a => a ∈ Set.range (E.pad g i)) = fun a => P (u a) := by
  obtain ⟨s,hs⟩ := (E.see i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (E.onto i))
  have hr (x : U) : E.see i (s x) = x := LinearMap.congr_fun hs x
  refine ⟨LinearMap.snd K U G - g.comp (s.comp (LinearMap.fst K U G)),
    fun y => ∃ z, E.see i z = 0 ∧ g z = y,?_⟩
  funext a
  apply propext
  rw [E.pad_range]
  change (∃ x, E.read g i x = a) ↔ ∃ z, E.see i z = 0 ∧ g z = a.2 - g (s a.1)
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x-s (E.see i x),by rw [map_sub,hr,sub_self],map_sub _ _ _⟩
  · rintro ⟨z,hz,hg⟩
    refine ⟨z+s a.1,Prod.ext ?_ ?_⟩
    · change E.see i (z+s a.1) = a.1
      rw [map_add,hz,zero_add,hr]
    · change g (z+s a.1) = a.2
      rw [map_add,hg,sub_add_cancel]

theorem comparison (i j : K) :
    let D := overlap (E.read g i) (E.read g j)
    (D.decode ∘ D.left) ∘ E.pad g i = (E.family g).pair i j ∧
    (D.decode ∘ D.right) ∘ E.pad g j = (E.family g).pair j i := by
  intro D
  constructor
  · funext a
    obtain ⟨x,rfl⟩ := (E.family g).onto a
    simp only [Function.comp_apply,pad_see,Overlap.decode_left]
    ext z
    unfold Polar.Family.pair
    change (∃ w, E.read g i w = E.read g i x ∧ E.read g j w = E.read g j z) ↔ _
    simp only [eq_read]
    rfl
  · funext a
    obtain ⟨x,rfl⟩ := (E.family g).onto a
    simp only [Function.comp_apply,pad_see,Overlap.decode_right]
    ext z
    unfold Polar.Family.pair
    change (∃ w, E.read g j w = E.read g j x ∧ E.read g i w = E.read g i z) ↔ _
    simp only [eq_read]
    rfl

end Observation
end Shortening
#print axioms Shortening.Observation.pad_small
#print axioms Shortening.Observation.comparison
