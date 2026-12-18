import UInverse
import LinearOverlap

namespace HardRank
noncomputable section
open Shortening
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {m n : ℕ}
    (e : M ≃ₗ[K] (Fin n → K)) (f : N ≃ₗ[K] (Fin m → K)) (L R : M →ₗ[K] N)

/-- A concrete common comparison. The other proofs use an arbitrary
    separator of the image of ker R under L. Here we compute it. -/
def compare : Overlap L R where
  left := cut e f (L.comp (toKer e f R))
  right := (cut e f (L.comp (toKer e f R))).comp (L.comp (liftImage e f R))
  exactness := by
    intro x y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← sub_eq_zero,← map_sub,cut_eq,image_ker]
    constructor
    · rintro ⟨w,hw,hL⟩
      exact ⟨w + liftImage e f R (R y),by rw [map_add,hL,sub_add_cancel],
        by rw [map_add,hw,zero_add,liftImage_on]⟩
    · rintro ⟨w,hw,hR⟩
      exact ⟨w - liftImage e f R (R y),by rw [map_sub,hR,liftImage_on,sub_self],
        by rw [map_sub,hw]⟩

variable {T : Type} [AddCommGroup T] [Module K T] {t : ℕ}
    (g : T ≃ₗ[K] (Fin t → K)) (z : M →ₗ[K] T)

/-- Check that a proposed pair of observation and tag has a lift.
    The result uses only as many measurements as there are tag coordinates. -/
def padCheck : N × T →ₗ[K] T :=
  LinearMap.snd K N T - z.comp ((liftImage e f L).comp (LinearMap.fst K N T))

def padImage := cut e g (z.comp (toKer e f L))

theorem pad_ok (hs : Function.Surjective L) (v : N × T) :
    v ∈ Set.range (L.prod z) ↔ padImage e f L g z (padCheck e f L z v) = 0 := by
  rw [padImage,cut_eq,image_ker]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x - liftImage e f L (L x),by rw [map_sub,liftImage_on,sub_self],map_sub _ _ _⟩
  · rintro ⟨w,hw,hz⟩
    have hv : L (liftImage e f L v.1) = v.1 := by
      obtain ⟨x,hx⟩ := hs v.1
      rw [← hx,liftImage_on]
    refine ⟨w + liftImage e f L v.1,Prod.ext ?_ ?_⟩
    · exact (map_add L _ _).trans (by rw [hw,hv,zero_add])
    · change z (w+_) = _
      change z w = v.2 - z (liftImage e f L v.1) at hz
      rw [map_add,hz,sub_add_cancel]

section Families
variable {X : Type} {A : View X}
    {K M N : X → Type} [∀ x, Field (K x)] [∀ x, AddCommGroup (M x)] [∀ x, Module (K x) (M x)]
    [∀ x, AddCommGroup (N x)] [∀ x, Module (K x) (N x)]
    {r : (x : X) → Numbering (K x)} {n m : X → ℕ}
    {e : (x : X) → M x ≃ₗ[K x] (Fin (n x) → K x)}
    {f : (x : X) → N x ≃ₗ[K x] (Fin (m x) → K x)}
    {L R : (x : X) → M x →ₗ[K x] N x}

theorem MapCan.comparison (h : MapCan A r e f L) (h' : MapCan A r e f R) (k : FieldOps A r) :
    MapCan A r f f (fun x => (compare (e x) (f x) (L x) (R x)).left) ∧
    MapCan A r f f (fun x => (compare (e x) (f x) (L x) (R x)).right) := by
  have hc := (h.compose (h'.ker k)).out k
  exact ⟨hc,hc.compose (h.compose (h'.lift k))⟩

end Families
end
end HardRank
#print axioms HardRank.pad_ok
#print axioms HardRank.MapCan.comparison
