import RankSlices
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
open Module
open scoped Classical
noncomputable section
namespace Shortening
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

structure Update (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  form : V →ₗ[K] K
  add : V

namespace Update

def act (d : Update K V) : V →ₗ[K] V := LinearMap.id + d.form.smulRight d.add

@[simp] theorem act_apply (d : Update K V) (x : V) : d.act x = x + d.form x • d.add := rfl

def idle : Update K V := ⟨0,0⟩

@[simp] theorem act_idle : (idle : Update K V).act = LinearMap.id := by
  ext
  simp [idle]

theorem separate {W : Submodule K V} {x : V} (hx : x ∉ W) :
    ∃ f : V →ₗ[K] K, (∀ w ∈ W, f w = 0) ∧ f x = 1 := by
  have hn : W.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one K hn
  refine ⟨g.comp W.mkQ,fun w hw => ?_,hg⟩
  have he : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
  rw [LinearMap.comp_apply,he,map_zero]

theorem choose_form {W : Submodule K V} {x : V} (hx : x ∉ W) (y : V) :
    ∃ f : V →ₗ[K] K, (∀ w ∈ W, f w = 0) ∧ f x = 1 ∧ (f y = 0 → y ∈ W) := by
  obtain ⟨f,hf,he⟩ := separate hx
  by_cases hy : y ∈ W
  · exact ⟨f,hf,he,fun _ => hy⟩
  by_cases h : f y = 0
  · obtain ⟨g,hg,h1⟩ := separate hy
    refine ⟨f + (g - (g x) • f),?_,?_,?_⟩
    · intro w hw
      simp [hg w hw,hf w hw]
    · simp [he]
    · simp [h,h1]
  exact ⟨f,hf,he,fun ht => False.elim (h ht)⟩

/-- Move one more input to its target. A singular update only loses
information already discarded by the target. -/
theorem improve (A T : V →ₗ[K] V) (hk : LinearMap.ker T ≤ LinearMap.ker A)
    (hne : T ≠ A) : ∃ d : Update K V,
    LinearMap.ker (d.act.comp T) ≤ LinearMap.ker A ∧
    LinearMap.ker (T-A) < LinearMap.ker (d.act.comp T - A) := by
  obtain ⟨x,hx⟩ := not_forall.mp (fun h : ∀ x, T x = A x => hne (LinearMap.ext h))
  let W := (LinearMap.ker (T-A)).map T
  have hu (z : V) : z ∈ LinearMap.ker (T-A) ↔ T z = A z := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  have hn : T x ∉ W := by
    rintro ⟨z,hz,h⟩
    have hy : A (z-x) = 0 := hk (LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self]))
    rw [map_sub,sub_eq_zero] at hy
    exact hx (h.symm.trans (((hu z).mp hz).trans hy))
  obtain ⟨f,hf,he,hc⟩ := choose_form hn (A x)
  let d : Update K V := ⟨f,A x - T x⟩
  have hd (z : V) : d.act.comp T z = T z + f (T z) • (A x - T x) := rfl
  refine ⟨d,?_,?_,?_⟩
  · intro z hz
    rw [LinearMap.mem_ker,hd] at hz
    have ht : T z = f (T z) • (T x - A x) := by
      rw [← neg_sub,smul_neg]
      exact eq_neg_of_add_eq_zero_left hz
    have ha := congrArg f ht
    rw [map_smul,map_sub,he,smul_eq_mul] at ha
    have hp : f (T z) * f (A x) = 0 := by linear_combination ha
    rcases mul_eq_zero.mp hp with h|h
    · exact hk (LinearMap.mem_ker.mpr (by rw [ht,h,zero_smul]))
    obtain ⟨w,hw,hw'⟩ := hc h
    have hy : T (z - f (T z) • (x-w)) = 0 := by
      rw [map_sub,map_smul,map_sub,hw',← ht,sub_self]
    have hr : A (z - f (T z) • (x-w)) = 0 := hk (LinearMap.mem_ker.mpr hy)
    rw [map_sub,map_smul,map_sub,← (hu w).mp hw,hw',sub_self,smul_zero,sub_zero] at hr
    exact hr
  · intro z hz
    have h0 := hf (T z) ⟨z,hz,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,hd,h0,zero_smul,add_zero,(hu z).mp hz,sub_self]
  · intro h
    apply hx
    apply (hu x).mp
    apply h
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,hd,he,one_smul]
    abel

def run (steps : ℕ → Update K V) (T : V →ₗ[K] V) : ℕ → V →ₗ[K] V
  | 0 => T
  | i+1 => (steps i).act.comp (run steps T i)

theorem next (q : ℕ → Update K V) (T : V →ₗ[K] V) (k : ℕ) :
    run q T (k+1) = (q k).act.comp (run q T k) := rfl

theorem run_cons (d : Update K V) (q : ℕ → Update K V) (T : V →ₗ[K] V) (k : ℕ) :
    run (fun i => Nat.casesOn i d q) T (k+1) = run q (d.act.comp T) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [next _ _ (k+1),ih]
    rfl

theorem run_idle (T : V →ₗ[K] V) (k : ℕ) : run (fun _ => idle) T k = T := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,ih,act_idle,LinearMap.id_comp]

variable [FiniteDimensional K V]

theorem complete (A T : V →ₗ[K] V) (hk : LinearMap.ker T ≤ LinearMap.ker A) (k : ℕ)
    (hk' : finrank K (LinearMap.range (T-A)) ≤ k) :
    ∃ q, run q T k = A := by
  induction k generalizing T with
  | zero =>
    by_cases he : T = A
    · exact ⟨fun _ => idle,he⟩
    obtain ⟨d,_,hd⟩ := improve _ _ hk he
    have h1 := Submodule.finrank_lt_finrank_of_lt hd
    have h2 := (LinearMap.ker (d.act.comp T-A)).finrank_le
    have h3 := (T-A).finrank_range_add_finrank_ker
    omega
  | succ k ih =>
    by_cases he : T = A
    · exact ⟨fun _ => idle,(run_idle _ _).trans he⟩
    obtain ⟨d,hk1,hd⟩ := improve _ _ hk he
    have h1 := Submodule.finrank_lt_finrank_of_lt hd
    have h2 := (d.act.comp T-A).finrank_range_add_finrank_ker
    have h3 := (T-A).finrank_range_add_finrank_ker
    obtain ⟨q,hq⟩ := ih _ hk1 (by omega)
    exact ⟨_,(run_cons d q T k).trans hq⟩

theorem necessary (q : ℕ → Update K V) (T : V →ₗ[K] V) (k : ℕ) :
    finrank K (LinearMap.range (T - run q T k)) ≤ k := by
  induction k with
  | zero =>
    rw [run,sub_self,LinearMap.range_zero]
    simp
  | succ k ih =>
    let u := (LinearMap.id : K →ₗ[K] K).smulRight (q k).add
    have h : LinearMap.range (T - run q T (k+1)) ≤
        LinearMap.range (T - run q T k) ⊔ LinearMap.range u := by
      rintro _ ⟨x,rfl⟩
      apply Submodule.mem_sup.mpr
      refine ⟨_,⟨x,rfl⟩,_,⟨-((q k).form (run q T k x)),rfl⟩,?_⟩
      rw [LinearMap.sub_apply,LinearMap.sub_apply,next _ _ k,LinearMap.comp_apply,act_apply]
      simp only [u,LinearMap.smulRight_apply,LinearMap.id_apply,neg_smul]
      abel
    have hu : finrank K (LinearMap.range u) ≤ 1 := u.finrank_range_le.trans_eq (finrank_self K)
    exact (Submodule.finrank_mono h).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add ih hu))

/-- Sharp length, with zero updates permitted for padding. -/
theorem exact_length (A : V →ₗ[K] V) (k : ℕ) :
    (∃ q, run q LinearMap.id k = A) ↔ finrank K (LinearMap.range (LinearMap.id-A)) ≤ k := by
  constructor
  · rintro ⟨q,rfl⟩
    exact necessary q _ _
  exact complete A _ (by simp) k

theorem factor (A : V →ₗ[K] V) (k : ℕ) (hk : finrank K V ≤ k) :
    ∃ q, run q LinearMap.id k = A :=
  (exact_length A k).mpr ((LinearMap.id-A).finrank_range_le.trans hk)

end Update
end Shortening
#print axioms Shortening.Update.exact_length
#print axioms Shortening.Update.factor
