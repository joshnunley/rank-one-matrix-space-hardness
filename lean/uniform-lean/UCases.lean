import URule
noncomputable section
namespace HardRank
open scoped Classical

variable {X : Type} {A : View X} {I J : X → Type}
    {r : (x : X) → Numbering (I x)} {s : (x : X) → Numbering (J x)}

/-- Convert a case distinction on a numbered sum to a branch with its
    payload. Both branches receive access to the original input. -/
theorem Can.sumCases (hr : NatCan A fun x => (r x).card)
    {v : (x : X) → I x ⊕ J x} (hv : Elem A (fun x => (r x).sum (s x)) v)
    (f : (x : X) → I x ⊕ J x → V)
    (left : ∀ {Y : Type} {B : View Y} {u : Y → X} {w : (y : Y) → I (u y)},
      Access A B u → Elem B (fun y => r (u y)) w → Can B (fun y => f (u y) (.inl (w y))))
    (right : ∀ {Y : Type} {B : View Y} {u : Y → X} {w : (y : Y) → J (u y)},
      Access A B u → Elem B (fun y => s (u y)) w → Can B (fun y => f (u y) (.inr (w y)))) :
    Can A (fun x => f x (v x)) := by
  let j (x : X) := ((r x).sum (s x)).ix (v x)
  apply (Test.lt hv.idx hr).split
  · let Y := {x // (j x).val < (r x).card}
    let g := A.access (Subtype.val : Y → X)
    let k (y : Y) : Fin (r y.val).card := ⟨(j y.val).val,y.property⟩
    let w (y : Y) := (r y.val).ix.symm (k y)
    have h := Elem.unindex (fun y : Y => r y.val) k (hv.idx.pull g)
    apply (left g h).cong
    intro y
    apply congrArg (f y.val)
    apply ((r y.val).sum (s y.val)).num_inj
    change (r y.val).num (w y) = (j y.val).val
    simp only [Numbering.num,w,Equiv.apply_symm_apply,k]
  · let Y := {x // ¬(j x).val < (r x).card}
    let g := A.access (Subtype.val : Y → X)
    let k (y : Y) : Fin (s y.val).card := ⟨(j y.val).val - (r y.val).card,by
      have : (j y.val).val < (r y.val).card + (s y.val).card := (j y.val).isLt
      have := y.property; omega⟩
    let w (y : Y) := (s y.val).ix.symm (k y)
    have h := Elem.unindex (fun y : Y => s y.val) k ((hv.idx.pull g).sub (hr.pull g))
    apply (right g h).cong
    intro y
    apply congrArg (f y.val)
    apply ((r y.val).sum (s y.val)).num_inj
    change (r y.val).card + (s y.val).num (w y) = (j y.val).val
    simp only [Numbering.num,w,Equiv.apply_symm_apply,k]
    exact Nat.add_sub_of_le (le_of_not_gt y.property)

theorem Can.optCases {v : (x : X) → Option (I x)} (hv : Elem A (fun x => (r x).opt) v)
    (f : (x : X) → Option (I x) → V)
    (none : Can A (fun x => f x none))
    (some : ∀ {Y : Type} {B : View Y} {u : Y → X} {w : (y : Y) → I (u y)},
      Access A B u → Elem B (fun y => r (u y)) w → Can B (fun y => f (u y) (some (w y)))) :
    Can A (fun x => f x (v x)) := by
  have h : Elem A (fun x => Numbering.unit.sum (r x)) (fun x => optEquiv _ (v x)) := hv
  have hs := Can.sumCases (r:=fun _ => Numbering.unit) (s:=r) (A.lit 1) h
    (fun x z => f x ((optEquiv _).symm z))
    (fun a _ => none.pull a) (fun a he => some a he)
  exact hs.cong fun x => by rw [Equiv.symm_apply_apply]

theorem Can.bitCases {b : X → Bool} (hb : BitCan A b) (f : X → Bool → V)
    (hf : Can A (fun x => f x false)) (ht : Can A (fun x => f x true)) :
    Can A (fun x => f x (b x)) := by
  apply (hb.cond ht hf).cong
  intro x; cases b x <;> rfl

theorem Elem.toFin {d : X → ℕ} {v : (x : X) → Fin (d x)}
    (hv : Elem A (fun x => Numbering.fin (d x)) v) :
    NatCan A (fun x => (v x).val) := hv

theorem Elem.ofFin {d : X → ℕ} (v : (x : X) → Fin (d x))
    (hv : NatCan A fun x => (v x).val) : Elem A (fun x => Numbering.fin (d x)) v := hv

theorem Elem.conditional {b : X → Bool} (hb : BitCan A b)
    {v w : (x : X) → I x} (h : Elem A r v) (k : Elem A r w) :
    Elem A r (fun x => if b x then v x else w x) := hb.test.iteElem h k

theorem Test.can {P : X → Prop} (hp : Test A P) [DecidablePred P] :
    Can A (fun x => V.bit (Decidable.decide (P x))) := hp.decide

end HardRank
#print axioms HardRank.Can.sumCases
#print axioms HardRank.Can.optCases
