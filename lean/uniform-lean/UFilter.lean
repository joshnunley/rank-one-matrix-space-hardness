import UFour

namespace HardRank
noncomputable section
namespace Numbering
variable {I : Type} (r : Numbering I) (w : Set I)

def inSet (j : Fin r.card) := r.ix.symm j ∈ w
theorem checked (i : ↥w) : r.inSet w (r.ix i.val) := by simp [inSet]

/-- Retain just the selected indices in their original order. -/
def keep : Numbering ↥w where
  card := Pack.size (r.inSet w)
  ix := {
    toFun i := ⟨Pack.count (r.inSet w) (r.ix i.val).val,
      Pack.lt _ (r.checked w i) (r.ix i.val).isLt⟩
    invFun j := ⟨r.ix.symm (Pack.nth (r.inSet w) j),(Pack.spec _ j).1⟩
    left_inv i := by
      apply Subtype.ext
      dsimp only
      rw [Pack.unique _ (Pack.spec _ _).1 (r.checked w i) (Pack.spec _ _).2,
        Equiv.symm_apply_apply]
    right_inv j := by
      apply Fin.ext
      dsimp only
      rw [Equiv.apply_symm_apply]
      exact (Pack.spec _ j).2 }

end Numbering

variable {X : Type} {A : View X} {I : X → Type} {r : (x : X) → Numbering (I x)}
    {w : (x : X) → Set (I x)} {v : (x : X) → ↥(w x)}

theorem Elem.keep (h : Selectors A (fun x => (r x).inSet (w x)))
    (hv : Elem A r (fun x => (v x).val)) :
    Elem A (fun x => (r x).keep (w x)) v :=
  h.count hv.idx (fun x => ((r x).ix (v x).val).isLt.le)

theorem Elem.drop (h : Selectors A (fun x => (r x).inSet (w x)))
    (hn : NatCan A (fun x => (r x).card)) (hv : Elem A (fun x => (r x).keep (w x)) v) :
    Elem A r (fun x => (v x).val) := by
  apply (h.nth hn (fun x => ((r x).keep (w x)).ix (v x)) hv.idx).cong
  intro x
  exact congrArg Fin.val (Pack.unique _ (Pack.spec _ _).1 ((r x).checked (w x) (v x))
    (Pack.spec _ _).2)

theorem Test.existsEnum (hr : NatCan A (fun x => (r x).card))
    (P : (x : X) → I x → Prop)
    (test : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : (y : Y) → I (u y)},
      Access A B u → Elem B (fun y => r (u y)) i → Test B (fun y => P (u y) (i y))) :
    Test A (fun x => ∃ i, P x i) :=
  (Test.forallEnum (r:=r) hr (fun x i => ¬ P x i)
    (fun a hi => (test a hi).not)).not.cong fun _ => by simp

theorem Elem.none (A : View X) (r : (x : X) → Numbering (I x)) :
    Elem A (fun x => (r x).opt) (fun _ => none) := A.lit 0

theorem Elem.some {z : (x : X) → I x} (h : Elem A r z) :
    Elem A (fun x => (r x).opt) (fun x => some (z x)) := (A.lit 1).add h.idx

end
end HardRank
#print axioms HardRank.Elem.drop
#print axioms HardRank.Test.existsEnum
