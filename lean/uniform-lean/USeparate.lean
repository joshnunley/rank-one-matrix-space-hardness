import UInverse
import LinearUpdates

/- Deterministic replacement for the dual-space choice in Update.improve. -/
noncomputable section
open scoped Classical
namespace HardRank.Factor
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}

/-- Only the first nonzero coordinate of w contributes. -/
def weight (w : Fin n → K) (i : Fin n) :=
  if ∀ j : Fin n, j.val < i.val → w j = 0 then (w i)⁻¹ else 0

def normal (w : Fin n → K) : (Fin n → K) →ₗ[K] K :=
  ∑ i, weight w i • LinearMap.proj i

theorem normal_apply (w v : Fin n → K) : normal w v = ∑ i, weight w i * v i := by
  simp [normal,LinearMap.sum_apply]

theorem normal_one {w : Fin n → K} (h : w ≠ 0) : normal w w = 1 := by
  let s := Finset.univ.filter fun i => w i ≠ 0
  have hm (i : Fin n) : i ∈ s ↔ w i ≠ 0 := by simp [s]
  have hh : s.Nonempty := by
    by_contra hn
    apply h; funext i
    exact by_contra fun hi => hn ⟨i,(hm i).mpr hi⟩
  obtain ⟨i,hi,hle⟩ := Finset.exists_min_image s Fin.val hh
  have hz := (hm i).mp hi
  have prev : ∀ j : Fin n, j.val < i.val → w j = 0 :=
    fun j hj => by_contra fun he => hj.not_ge (hle j ((hm j).mpr he))
  rw [normal_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [weight,if_pos prev,inv_mul_cancel₀ hz]
  intro j _ ne
  rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => ne (Fin.ext e)) with hj|hj
  · rw [prev j hj,mul_zero]
  rw [weight,if_neg (fun hh => hz (hh i hj)),zero_mul]

variable (e : M ≃ₗ[K] (Fin n → K)) (W : M →ₗ[K] M)

def form (x : M) : M →ₗ[K] K :=
  (normal (e (cut e e W x))).comp (e.toLinearMap.comp (cut e e W))

theorem form_zero (x z : M) (hz : z ∈ LinearMap.range W) : form e W x z = 0 := by
  simp [form,(cut_eq _ _ _ _).mpr hz]

theorem form_one (x : M) (hx : x ∉ LinearMap.range W) : form e W x x = 1 := by
  apply normal_one
  intro h
  exact hx ((cut_eq e e W x).mp (e.injective (h.trans (map_zero e).symm)))

def adapted (x y : M) : M →ₗ[K] K :=
  let f := form e W x
  let g := form e W y
  if f y = 0 then f + (g - (g x) • f) else f

theorem adapted_zero (x y z : M) (hz : z ∈ LinearMap.range W) : adapted e W x y z = 0 := by
  simp only [adapted]
  split <;> simp [form_zero _ _ _ _ hz]

theorem adapted_one (x y : M) (hx : x ∉ LinearMap.range W) : adapted e W x y x = 1 := by
  simp only [adapted]
  split <;> simp [form_one e W x hx]

theorem adapted_mem (x y : M) (h : adapted e W x y y = 0) : y ∈ LinearMap.range W := by
  by_contra hn
  simp only [adapted] at h
  split at h
  · rename_i hz
    simp [form_one e W y hn,hz] at h
  · contradiction

end HardRank.Factor
#print axioms HardRank.Factor.adapted_one
#print axioms HardRank.Factor.adapted_mem
