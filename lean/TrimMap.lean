import LinearOverlap
open Module Polynomial
open scoped Classical
noncomputable section
namespace Shortening
variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    {d t p : ℕ}

def trimMap (d t : ℕ) (a : K) : K[X] →ₗ[K] K[X] where
  toFun := Jet.trim d t a
  map_add' := by
    intro f g
    have h := Jet.trim_sub d t a (f+g) g
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  map_smul' := by
    intro c f
    change Jet.trim d t a (c • f) = c • Jet.trim d t a f
    induction t generalizing f with
    | zero => rfl
    | succ t ih =>
      have he : Jet.lower (d+t) a (c • f) = c • Jet.lower (d+t) a f := by
        rw [Jet.lower,Jet.lower,derivative_smul, mul_smul_comm,mul_smul_comm,smul_sub]
      rw [Jet.trim,he,ih]
      rfl

theorem degree_small (hd : 0 < d) (f : ↥(degreeLT K d)) : f.val.natDegree < d := by
  by_cases h : f.val = 0
  · simpa [h] using hd
  exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp f.property)

def shortPoly (hd : 0 < d) (t : ℕ) (a : K) :
    ↥(degreeLT K (d+t)) →ₗ[K] ↥(degreeLT K d) :=
  ((trimMap d t a).comp (degreeLT K (d+t)).subtype).codRestrict _ fun f =>
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (Jet.trim_deg hd a (degree_small (by omega : 0 < d+t) f))))

theorem trim_eval (hd : 0 < d) (t : ℕ) (a : K) (f : ↥(degreeLT K (d+t))) :
    (shortPoly hd t a f).val = Jet.trim d t a f.val := rfl

theorem trim_low_inj [CharP K p] (hd : 0 < d) (hp : d+t ≤ p) (a : K)
    {f g : K[X]} (hf : f.natDegree < d) (hg : g.natDegree < d)
    (he : Jet.trim d t a f = Jet.trim d t a g) : f = g := by
  have hs := (natDegree_sub_le f g).trans_lt (max_lt hf hg)
  have h := (Jet.trim_zero hd hp a (hs.trans_le (Nat.le_add_right d t))).mp
    (by rw [Jet.trim_sub,he,sub_self])
  by_contra hn
  have hb := natDegree_le_of_dvd h (sub_ne_zero.mpr hn)
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hb
  exact (not_lt.mpr hb) hs

theorem onto_trim [Fintype K] [CharP K p] (hd : 0 < d) (hp : d+t ≤ p) (a : K) :
    Function.Surjective (shortPoly hd t a) := by
  let inc (f : ↥(degreeLT K d)) : ↥(degreeLT K (d+t)) :=
    ⟨f.val, degreeLT_mono (Nat.le_add_right d t) f.property⟩
  let e := fun f => shortPoly hd t a (inc f)
  have hi : Function.Injective e := by
    intro f g hf
    have he : (shortPoly hd t a (inc f)).val = (shortPoly hd t a (inc g)).val :=
      congrArg Subtype.val hf
    rw [trim_eval,trim_eval] at he
    exact Subtype.ext (trim_low_inj hd hp a (degree_small hd f) (degree_small hd g) he)
  let _ : Finite ↥(degreeLT K d) := Finite.of_injective _ (degreeLTEquiv K d).injective
  intro y
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi y
  exact ⟨inc x,hx⟩

/-- Common linear observation used by all families, with an
independent set of additional scalar measurements. -/
structure Observation (K V U : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] (d t : ℕ) where
  enc : V →ₗ[K] K[X]
  inj : Function.Injective enc
  small : ∀ x, (enc x).natDegree < d+t+t
  see : K → V →ₗ[K] U
  onto : ∀ i, Function.Surjective (see i)
  same : ∀ i x y, see i x = see i y ↔
    Jet.trim (d+t) t i (enc x) = Jet.trim (d+t) t i (enc y)

def observe [Fintype K] [CharP K p] (hd : 0 < d) (hp : d+t+t ≤ p)
    (e : V ≃ₗ[K] ↥(degreeLT K (d+t+t))) : Observation K V (Fin (d+t) → K) d t where
  enc := (degreeLT K (d+t+t)).subtype.comp e.toLinearMap
  inj := (degreeLT K (d+t+t)).subtype_injective.comp e.injective
  small := fun x => degree_small (by omega) (e x)
  see i := (degreeLTEquiv K (d+t)).toLinearMap.comp
    ((shortPoly (by omega : 0 < d+t) t i).comp e.toLinearMap)
  onto i := (degreeLTEquiv K (d+t)).surjective.comp ((onto_trim (by omega) hp i).comp e.surjective)
  same i x y := by
    change degreeLTEquiv K (d+t) (shortPoly (by omega) t i (e x)) =
      degreeLTEquiv K (d+t) (shortPoly (by omega) t i (e y)) ↔ _
    rw [EmbeddingLike.apply_eq_iff_eq]
    exact Subtype.ext_iff

def polynomialBasis [FiniteDimensional K V] (h : finrank K V = d) :
    V ≃ₗ[K] ↥(degreeLT K d) :=
  (LinearEquiv.ofFinrankEq V (Fin d → K) (by rw [h,finrank_pi,Fintype.card_fin])).trans
    (degreeLTEquiv K d).symm

end Shortening
#print axioms Shortening.onto_trim
#print axioms Shortening.observe
