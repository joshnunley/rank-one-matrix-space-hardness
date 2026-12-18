import UKernel
import UProblem

namespace HardRank
noncomputable section
open Matrix DistanceRank

variable {X : Type} {A : View X} {F : Type} [Field F] {w : ℕ}
    {n m d : X → ℕ}

omit [Field F] in
/-- Emit an entire dense basis using its coordinate algorithm. -/
theorem can_dense (enc : F ↪ (Fin w → Bool)) {e : Numbering F}
    (hn : NatCan A n) (hd : NatCan A d)
    (M : (x : X) → Fin (d x) → Square F (n x))
    (he : ∀ {Y : Type} {B : View Y} {u : Y → X}
      (k : (y : Y) → Fin (d (u y))) (i j : (y : Y) → Fin (n (u y))),
      Access A B u → NatCan B (fun y => (k y).val) → NatCan B (fun y => (i y).val) →
      NatCan B (fun y => (j y).val) → Elem B (fun _ => e) (fun y => M (u y) (k y) (i y) (j y))) :
    Can A (fun x => dense enc (M x)) := by
  apply Can.pair hn
  apply Can.pair hd
  apply Can.tab hd
  intro Y B u k a hk
  apply Can.tab (hn.pull a)
  intro Z C v i b hi
  apply Can.tab (hn.pull (a.trans b))
  intro T D z j g hj
  have hh := he (fun t => k (v (z t))) (fun t => i (z t)) j ((a.trans b).trans g)
    (hk.pull (b.trans g)) (hi.pull g) hj
  exact hh.lookup (fun c => V.tab (fun b => V.bit (enc c b)))

theorem can_identity (enc : F ↪ (Fin w → Bool)) (e : Numbering F) (hn : NatCan A n) :
    Can A (fun x => dense enc (fun _ : Fin 1 => (1 : Square F (n x)))) := by
  apply can_dense (e:=e) enc hn (A.lit 1)
  intro Y B u k i j a hk hi hj
  exact ((FieldOps.fixed B e).identity (hn.pull a)).get i j hi hj

namespace Elim
variable {m n : ℕ}

def print (enc : F ↪ (Fin w → Bool)) (H : Matrix (Fin m) (Fin (n*n)) F) :=
  if Pack.size (free (reduce H m)) = 0 then
    dense enc (fun _ : Fin 1 => (1 : Square F n)) else dense enc (basis H)

/-- If elimination leaves no nonzero solution, emit the identity as a
    singleton basis. This branch cannot represent a YES input. -/
theorem print_ok (enc : F ↪ (Fin w → Bool)) (H : Matrix (Fin m) (Fin (n*n)) F) (hn : 1 < n) :
    ∃ (d : ℕ) (B : Fin d → Square F n), print enc H = dense enc B ∧
      0 < d ∧ LinearIndependent F B ∧
      (∀ Y ∈ spaceOf H, Y ∈ Submodule.span F (Set.range B)) ∧
      (∀ Y ∈ Submodule.span F (Set.range B), Y ≠ 0 → Y.rank = n ∨ Y ∈ spaceOf H) := by
  unfold print
  split
  · rename_i h
    let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    refine ⟨1,fun _ => 1,rfl,by decide,LinearIndependent.of_subsingleton 0 one_ne_zero,?_,?_⟩
    · rw [empty_kernel H h]
      intro Y hY; simp only [Submodule.mem_bot] at hY; simp [hY]
    intro Y hY h0
    left
    rw [Set.range_const,Submodule.mem_span_singleton] at hY
    obtain ⟨a,rfl⟩ := hY
    have ha : a ≠ 0 := by intro h; simp [h] at h0
    have hu : IsUnit (a • (1 : Square F n)) := by
      apply isUnit_iff_exists.mpr
      refine ⟨a⁻¹ • (1 : Square F n),?_,?_⟩
      · rw [Matrix.smul_mul,one_mul,smul_smul,mul_inv_cancel₀ ha,one_smul]
      · rw [Matrix.smul_mul,one_mul,smul_smul,inv_mul_cancel₀ ha,one_smul]
    rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin]
  · rename_i h
    obtain ⟨hi,he⟩ := basis_ok H
    exact ⟨_,_,rfl,Nat.pos_of_ne_zero h,hi,fun _ hy => he.symm ▸ hy,fun _ hy _ => Or.inr (he ▸ hy)⟩

variable {m n : X → ℕ} {H : (x : X) → Matrix (Fin (m x)) (Fin (n x*n x)) F}

theorem can_print (enc : F ↪ (Fin w → Bool)) {e : Numbering F}
    (hm : NatCan A m) (hn : NatCan A n) (hh : Mat A (fun _ => e) H) :
    Can A (fun x => print enc (H x)) := by
  have hp := (FieldOps.fixed A e).reduce hm (hn.mul hn) hh
  have hs : Selectors A (fun x => free (reduce (H x) (m x))) := can_free (FieldOps.fixed A e) hp
  have hd := hs.size (hn.mul hn)
  have hb := can_kept (FieldOps.fixed A e) (hn.mul hn) hp
  apply Can.ifZero hd (can_identity enc e hn)
  apply can_dense (e:=e) enc hn hd
  intro Y B u k i j a hk hi hj
  have h : NatCan B (fun y => (finProdFinEquiv (i y,j y)).val) := by
    apply ((hi.mul (hn.pull a)).add hj).cong
    intro y
    exact (times_val (Equiv.refl _) (Equiv.refl _) (i y) (j y)).symm
  exact (hb.pull a).get k (fun y => finProdFinEquiv (i y,j y)) hk h

end Elim
end
end HardRank
#print axioms HardRank.Elim.print_ok
#print axioms HardRank.Elim.can_print
