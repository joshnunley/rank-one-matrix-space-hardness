import UCompact
import UProject
import UTransfer

noncomputable section
namespace HardRank.Elim
open Matrix DistanceRank
variable {F : Type} [Field F] {n m : ℕ}

def free (P : Sq F n) (i : Fin n) := P i i = 1
def kept (P : Sq F n) : Fin (Pack.size (free P)) → Vec F n :=
  P.col ∘ Pack.nth (free P)

theorem active {P : Sq F n} (h : Reduced P) {i : Fin n} (hi : free P i) (j : Fin n) :
    P i j = if i = j then 1 else 0 := by
  rcases h i with z|e
  · exact (zero_ne_one ((congrFun z i).symm.trans hi)).elim
  · exact e j

theorem independent {P : Sq F n} (h : Reduced P) : LinearIndependent F (kept P) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let k := Pack.nth (free P)
  have he := congrFun hg (k i)
  rw [Finset.sum_apply,Finset.sum_eq_single i] at he
  · change g i * P (k i) (k i) = 0 at he
    rw [active h (Pack.spec _ i).1,if_pos rfl,mul_one] at he
    exact he
  · intro j _ hj
    change g j * P (k i) (k j) = 0
    have hn : k i ≠ k j := fun e => hj ((Pack.injective _ e).symm)
    rw [active h (Pack.spec _ i).1,if_neg hn,mul_zero]
  · simp

theorem spans {P : Sq F n} {H : Matrix (Fin m) (Fin n) F}
    (h : Projects P (fun v => H *ᵥ v = 0)) :
    Submodule.span F (Set.range (kept P)) = LinearMap.ker H.mulVecLin := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    have hh := h.into (Pi.single (Pack.nth (free P) k) 1)
    rw [mulVec_single_one] at hh
    exact hh
  intro v hv
  have ev : P *ᵥ v = ∑ i, v i • P.col i := by
    funext j
    simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← h.fixes v hv,ev]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rcases h.clean i with hi|hi
  · rw [hi]; exact Submodule.zero_mem _
  · obtain ⟨k,hk⟩ := Pack.covers (free P) i ((hi i).trans (if_pos rfl))
    exact Submodule.subset_span ⟨k,congrArg P.col hk⟩

def basis (H : Matrix (Fin m) (Fin (n*n)) F) :=
  (unpack F n).toLinearMap ∘ kept (reduce H m)

theorem basis_ok (H : Matrix (Fin m) (Fin (n*n)) F) :
    LinearIndependent F (basis H) ∧ Submodule.span F (Set.range (basis H)) = spaceOf H := by
  have hp := projects H
  refine ⟨(independent hp.clean).map' _ (LinearMap.ker_eq_bot.mpr (unpack F n).injective),?_⟩
  rw [basis,Set.range_comp,← Submodule.map_span,spans hp]
  rfl

theorem empty_kernel (H : Matrix (Fin m) (Fin (n*n)) F)
    (hz : Pack.size (free (reduce H m)) = 0) : spaceOf H = ⊥ := by
  rw [← (basis_ok H).2]
  let : IsEmpty (Fin (Pack.size (free (reduce H m)))) := ⟨fun i => by have := i.isLt; omega⟩
  simp

variable {X : Type} {A : View X} {K : X → Type} [∀ x, Field (K x)]
    {e : (x : X) → Numbering (K x)} {d : X → ℕ} {P : (x : X) → Sq (K x) (d x)}

theorem can_free (h : FieldOps A e) (hp : Mat A e P) : Selectors A (fun x => free (P x)) := by
  intro Y B u j a hj
  exact ((hp.pull a).get j j hj hj).eq (h.one.pull a)

theorem can_kept (h : FieldOps A e) (hd : NatCan A d) (hp : Mat A e P) :
    Mat A e (fun x => Matrix.of (kept (P x))) := by
  have hs : Selectors A (fun x => free (P x)) := can_free h hp
  apply Mat.tab (hs.size hd) hd
  intro Y B u i j a hi hj
  have hs' : Selectors B (fun y => free (P (u y))) := hs.pull a
  exact (hp.pull a).get j (fun y => Pack.nth (free (P (u y))) (i y))
    hj (hs'.nth (hd.pull a) i hi)

end HardRank.Elim
#print axioms HardRank.Elim.basis_ok
#print axioms HardRank.Elim.can_kept
