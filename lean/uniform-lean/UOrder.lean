import UDigits
import UProject
noncomputable section
namespace HardRank

namespace Numbering
def fin (n : ℕ) : Numbering (Fin n) := ⟨n,Equiv.refl _⟩

def prod {I J : Type} (u : Numbering I) (v : Numbering J) : Numbering (I × J) :=
  ⟨u.card * v.card,(Equiv.prodCongr u.ix v.ix).trans finProdFinEquiv⟩

def sum {I J : Type} (u : Numbering I) (v : Numbering J) : Numbering (I ⊕ J) :=
  ⟨u.card + v.card,(Equiv.sumCongr u.ix v.ix).trans finSumFinEquiv⟩

def bool : Numbering Bool := ⟨2,finTwoEquiv.symm⟩

theorem prod_val {I J : Type} (u : Numbering I) (v : Numbering J) (x : I × J) :
    (prod u v).num x = u.num x.1 * v.card + v.num x.2 := by
  change v.num x.2 + v.card * u.num x.1 = _
  rw [Nat.add_comm,Nat.mul_comm]

def powers {K : Type} [Nonempty K] (e : Numbering K) (d : ℕ) : Numbering (Fin d → K) :=
  ⟨e.card ^ d,(Equiv.ofBijective (fun j : Fin (e.card ^ d) => e.digits d j.val)
    ⟨e.digits_inj d,fun v => by
      obtain ⟨j,hj,h⟩ := e.covers v
      exact ⟨⟨j,hj⟩,h⟩⟩).symm⟩

theorem card_eq {K : Type} [Fintype K] (e : Numbering K) : e.card = Fintype.card K :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr e.ix.symm)

def via {K L : Type} (e : Numbering K) (f : L ≃ K) : Numbering L :=
  ⟨e.card,f.trans e.ix⟩

end Numbering

variable {X : Type} {A : View X} {d : X → ℕ}
    {I J : X → Type} {r : (x : X) → Numbering (I x)} {s : (x : X) → Numbering (J x)}

theorem Elem.unindex (r : (x : X) → Numbering (I x)) (i : (x : X) → Fin (r x).card)
    (hi : NatCan A fun x => (i x).val) :
    Elem A r (fun x => (r x).ix.symm (i x)) := by
  apply hi.cong
  intro x
  simp [Numbering.num]

theorem Elem.pair (hs : NatCan A (fun x => (s x).card))
    {v : (x : X) → I x} {w : (x : X) → J x} (hv : Elem A r v) (hw : Elem A s w) :
    Elem A (fun x => (r x).prod (s x)) (fun x => (v x,w x)) :=
  ((hv.idx.mul hs).add hw.idx).cong fun x => (Numbering.prod_val (r x) (s x) (v x,w x)).symm

theorem Elem.unpair (hs : NatCan A (fun x => (s x).card))
    {v : (x : X) → I x × J x} (h : Elem A (fun x => (r x).prod (s x)) v) :
    Elem A r (fun x => (v x).1) ∧ Elem A s (fun x => (v x).2) := by
  obtain ⟨h1,h2⟩ := hs.unpair (m:=fun x => (r x).card)
    (fun x => ((r x).prod (s x)).ix (v x)) h.idx
  have e (x : X) : finProdFinEquiv.symm (((r x).prod (s x)).ix (v x)) =
      ((r x).ix (v x).1,(s x).ix (v x).2) :=
    finProdFinEquiv.symm_apply_apply _
  exact ⟨h1.cong (fun x => by rw [e]; rfl),h2.cong (fun x => by rw [e]; rfl)⟩

theorem Elem.inl {v : (x : X) → I x} (s : (x : X) → Numbering (J x)) (h : Elem A r v) :
    Elem A (fun x => (r x).sum (s x)) (fun x => Sum.inl (v x)) := h

theorem Elem.inr {w : (x : X) → J x} (hr : NatCan A (fun x => (r x).card)) (h : Elem A s w) :
    Elem A (fun x => (r x).sum (s x)) (fun x => Sum.inr (w x)) := hr.add h.idx

theorem Test.forallEnum (hr : NatCan A (fun x => (r x).card))
    (P : (x : X) → I x → Prop)
    (test : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : (y : Y) → I (u y)},
      Access A B u → Elem B (fun y => r (u y)) i → Test B (fun y => P (u y) (i y))) :
    Test A (fun x => ∀ i, P x i) := by
  apply (Test.allFin hr (fun x j => P x ((r x).ix.symm j)) ?_).cong
  · exact fun x => Equiv.forall_congr_right (r x).ix.symm
  intro Y B u i a hi
  exact test a (Elem.unindex _ i hi)

theorem Elem.asVector [∀ x, Nonempty (I x)] (hr : NatCan A (fun x => (r x).card))
    (hd : NatCan A d) (hb : Small A.size (fun x => (r x).card ^ d x))
    {v : (x : X) → Fin (d x) → I x} (h : Elem A (fun x => (r x).powers (d x)) v) :
    Vector A r v := by
  have g := can_digits (e:=r) hr hd hb h.idx
  apply g.can.cong
  intro x
  exact congrArg (r x).vec (((r x).powers (d x)).ix.symm_apply_apply (v x))

theorem Vector.asElem [∀ x, Nonempty (I x)] (hr : NatCan A (fun x => (r x).card))
    (hd : NatCan A d) (hb : Small A.size (fun x => (r x).card ^ d x))
    {v : (x : X) → Fin (d x) → I x} (h : Vector A r v) :
    Elem A (fun x => (r x).powers (d x)) v := by
  apply (hr.powOfBound hd hb).search (fun x => (((r x).powers (d x)).ix (v x)).isLt.le)
  intro Y B u j a hj le
  have hdig := can_digits (e:=fun y => r (u y)) (hr.pull a) (hd.pull a)
    (a.size.trans (hb.lift u)) hj
  apply (Vector.eq (hd.pull a) hdig (h.pull a)).cong
  intro y
  let e := (r (u y)).powers (d (u y))
  let k : Fin e.card := ⟨j y,(le y).trans_lt (e.ix (v (u y))).isLt⟩
  change e.ix.symm k = v (u y) ↔ (e.ix (v (u y))).val ≤ j y
  rw [Equiv.symm_apply_eq,Fin.ext_iff]
  exact ⟨fun hk => hk.symm.le,fun hh => le_antisymm (le y) hh⟩

end HardRank
#print axioms HardRank.Vector.asElem
#print axioms HardRank.Test.forallEnum
