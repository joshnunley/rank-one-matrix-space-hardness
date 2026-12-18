import Witness
open AxisFit Transport Finset Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {T K R S : Type} [Field T] [Field K] [CommRing R] [CommRing S] {w m : ℕ}

/-- Fixed-length coefficient arrays, in increasing exponent order. -/
def unroll (T : Type) [Field T] (w : ℕ) : (Fin w → T) →ₗ[T] T[X] :=
  (degreeLT T w).subtype.comp (degreeLTEquiv T w).symm.toLinearMap

theorem unroll_inj : Function.Injective (unroll T w) :=
  (degreeLT T w).subtype_injective.comp (degreeLTEquiv T w).symm.injective

theorem unroll_small (f : Fin w → T) : (unroll T w f).degree < w :=
  mem_degreeLT.mp ((degreeLTEquiv T w).symm f).property

theorem unroll_nat (hw : 0 < w) (f : Fin w → T) : (unroll T w f).natDegree < w :=
  Shortening.degree_small hw ((degreeLTEquiv T w).symm f)

theorem unroll_coeff (f : Fin w → T) (i : Fin w) : (unroll T w f).coeff i = f i :=
  congrFun ((degreeLTEquiv T w).apply_symm_apply f) i

theorem unroll_array {f : T[X]} (hf : f.natDegree < w) :
    unroll T w (fun i => f.coeff i) = f := by
  let g : ↥(degreeLT T w) := ⟨f,mem_degreeLT.mpr (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr hf))⟩
  exact congrArg Subtype.val ((degreeLTEquiv T w).symm_apply_apply g)

def series (f : Fin m → R) (z : R) := ∑ i : Fin m, f i * z ^ (i:ℕ)

theorem unroll_eval (hw : 0 < w) (f : Fin w → T) (z : T) :
    eval z (unroll T w f) = series f z := by
  rw [eval_eq_sum_range' (unroll_nat hw f),← Fin.sum_univ_eq_sum_range]
  simp only [unroll_coeff,series]

theorem map_series (φ : R →+* S) (f : Fin m → R) (z : R) :
    φ (series f z) = series (φ ∘ f) (φ z) := by
  simp only [series,map_sum,map_mul,map_pow,Function.comp_apply]

omit [Field T] in
theorem series_inj (hm : 0 < m) {f g : Fin m → K} (b : T → K) (hi : Function.Injective b)
    [Fintype T] (hc : m ≤ Fintype.card T)
    (h : ∀ a, series f (b a) = series g (b a)) : f = g := by
  apply unroll_inj
  apply eq_of_degrees_lt_of_eval_finset_eq (univ.image b)
  · rw [card_image_of_injective _ hi,card_univ]
    exact (unroll_small _).trans_le (WithBot.coe_le_coe.mpr hc)
  · rw [card_image_of_injective _ hi,card_univ]
    exact (unroll_small _).trans_le (WithBot.coe_le_coe.mpr hc)
  intro z hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  rw [unroll_eval hm,unroll_eval hm,h]

theorem subst_eq (z : T[X]) (f : ℕ → T[X]) (m : ℕ) :
    Jet.substAt z m f = series (fun i : Fin m => f i) z := by
  induction m generalizing f with
  | zero => simp [Jet.substAt,series]
  | succ m ih =>
    rw [Jet.substAt,ih,series,series,Fin.sum_univ_succ (n:=m)]
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem series_deg {h : ℕ} (hw : 0 < w) (f : Fin m → T[X])
    (hf : ∀ i, (f i).natDegree < w) (z : T[X]) (hz : z.natDegree ≤ h) :
    (series f z).natDegree < w + m*h := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt (by omega : 0 < w + m*h) (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  have hh : (z^(i:ℕ)).natDegree ≤ m*h := by
    apply natDegree_pow_le.trans
    exact Nat.mul_le_mul i.isLt.le hz
  have := hf i
  omega

def node (h : ℕ) (a : T) := (X-C a)^h

theorem node_deg (h : ℕ) (a : T) : (node h a).natDegree = h := by
  rw [node,natDegree_pow,natDegree_X_sub_C,mul_one]

theorem node_inj (hh : 0 < w) : Function.Injective (node (T:=T) w) := by
  intro a b h
  have he := congrArg (eval a) h
  simp [node,zero_pow hh.ne'] at he
  by_contra hn
  exact pow_ne_zero w (sub_ne_zero.mpr hn) he.symm

end Outer
#print axioms Outer.series_inj
#print axioms Outer.subst_eq
#print axioms Outer.node_inj
