import UFactor

noncomputable section
namespace HardRank.Factor
open scoped Classical
open Shortening
variable {X : Type} {A : View X} {K M : X → Type} [∀ x, Field (K x)] [∀ x, AddCommGroup (M x)]
    [∀ x, Module (K x) (M x)] {n i : X → ℕ}
    {r : (x : X) → Numbering (K x)} {e : (x : X) → M x ≃ₗ[K x] (Fin (n x) → K x)}
    {L W T : (x : X) → M x →ₗ[K x] M x}
    {v w y : (x : X) → M x}
    (k : FieldOps A r)
include k

theorem can_normal (hn : NatCan A n) {v w : (x : X) → Fin (n x) → K x}
    (hv : Vector A r v) (hw : Vector A r w) :
    Elem A r (fun x => normal (v x) (w x)) := by
  simp only [normal_apply]
  apply k.sum hn
  intro Y B u j a hj
  have h := k.pull a
  apply h.mul _ ((hw.pull a).get j hj)
  have ht : Test B (fun y => ∀ i : Fin (n (u y)), i.val < (j y).val → v (u y) i = 0) := by
    apply Test.allFin (hn.pull a)
    intro Z C t i b hi
    have g := a.trans b
    have he := ((hv.pull g).get i hi).eq (k.zero.pull g)
    exact ((Test.lt hi (hj.pull b)).not.or he).cong fun _ => imp_iff_not_or.symm
  exact ht.iteElem (h.inv ((hv.pull a).get j hj)) h.zero

theorem can_form (h : MapCan A r e e W)
    (hv : Vector A r (fun x => e x (v x))) (hw : Vector A r (fun x => e x (w x))) :
    Elem A r (fun x => form (e x) (W x) (v x) (w x)) :=
  can_normal k h.src ((h.out k).apply (v:=v) hv) ((h.out k).apply (v:=w) hw)

theorem can_adapted (h : MapCan A r e e W)
    (hv : Vector A r (fun x => e x (v x))) (hy : Vector A r (fun x => e x (y x)))
    (hw : Vector A r (fun x => e x (w x))) :
    Elem A r (fun x => adapted (e x) (W x) (v x) (y x) (w x)) := by
  have test := (can_form k h (v:=v) (w:=y) hv hy).eq k.zero
  have hf := can_form k h (v:=v) (w:=w) hv hw
  have hg := can_form k h (v:=y) (w:=w) hy hw
  have ha := can_form k h (v:=y) (w:=v) hy hv
  apply (test.iteElem (k.add hf (k.sub hg (k.mul ha hf))) hf).cong
  intro x
  simp only [adapted]
  split <;> rfl

theorem can_unit (hn : NatCan A n) (hi : NatCan A i)
    (e : (x : X) → M x ≃ₗ[K x] (Fin (n x) → K x)) :
    Vector A r (fun x => e x (unit (e x) (i x))) := by
  simp only [unit,LinearEquiv.apply_symm_apply]
  apply Vector.tab hn
  intro Y B u j a hj
  exact (Test.eq hj (hi.pull a)).iteElem (k.one.pull a) (k.zero.pull a)

theorem can_step_form (h : MapCan A r e e L) (ht : MapCan A r e e T) (hi : NatCan A i)
    (hw : Vector A r (fun x => e x (w x))) :
    Elem A r (fun x => (improve (e x) (L x) (T x) (unit (e x) (i x))).form (w x)) := by
  let v (x : X) := unit (e x) (i x)
  have hv := can_unit k h.src hi e
  exact can_adapted k (ht.compose ((ht.sub h k).ker k))
    (v:=fun x => T x (v x)) (y:=fun x => L x (v x)) (w:=w)
    (ht.apply (v:=v) hv) (h.apply (v:=v) hv) hw

theorem can_step_add (h : MapCan A r e e L) (ht : MapCan A r e e T) (hi : NatCan A i) :
    Vector A r (fun x => e x (improve (e x) (L x) (T x) (unit (e x) (i x))).add) := by
  let v (x : X) := unit (e x) (i x)
  have hv := can_unit k h.src hi e
  apply (k.vsub h.src (h.apply (v:=v) hv) (ht.apply (v:=v) hv)).cong
  intro x; exact (map_sub (e x) _ _).symm

theorem can_improve (h : MapCan A r e e L) (ht : MapCan A r e e T) (hi : NatCan A i) :
    MapCan A r e e (fun x => (improve (e x) (L x) (T x) (unit (e x) (i x))).act) := by
  refine ⟨h.src,h.src,?_⟩
  intro Y B u v a hv
  have hz := can_step_form (k.pull a) (h.pull a) (ht.pull a) (hi.pull a) (w:=v) hv
  have hg := (can_step_add k h ht hi).pull a
  have hs := h.src.pull a
  apply ((k.pull a).vadd hs hv ((k.pull a).smul hs hz hg)).cong
  intro y
  rw [Update.act_apply,map_add,map_smul]

theorem can_state (h : MapCan A r e e L) (hi : NatCan A i) :
    MapCan A r e e (fun x => state (e x) (L x) (i x)) := by
  apply MapCan.of_mat k h.src h.src
  let st (x : X) (j : ℕ) := coeff (e x) (e x) (state (e x) (L x) j)
  apply Mat.iterate h.src h.src hi k.size st ((MapCan.identity r e h.src).mat k)
  intro Y B u j a hj hs _
  have hn := h.src.pull a
  have ht := MapCan.of_mat (k.pull a) hn hn
    (e:=fun y => e (u y)) (f:=fun y => e (u y))
    (L:=fun y => state (e (u y)) (L (u y)) (j y)) hs
  exact ((can_improve (k.pull a) (h.pull a) ht hj).compose ht).mat (k.pull a)

theorem can_steps (h : MapCan A r e e L) (hi : NatCan A i) :
    Vector A r (fun x => e x (steps (e x) (L x) (i x)).add) ∧
    ∀ v : (x : X) → M x, Vector A r (fun x => e x (v x)) →
      Elem A r (fun x => (steps (e x) (L x) (i x)).form (v x)) := by
  have ht := can_state k h hi
  exact ⟨can_step_add k h ht hi,fun v hv => can_step_form k h ht hi (w:=v) hv⟩

end HardRank.Factor
#print axioms HardRank.Factor.can_steps
