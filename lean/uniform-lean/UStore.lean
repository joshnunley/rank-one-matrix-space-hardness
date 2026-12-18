import UCoord
import UDeck

namespace HardRank
noncomputable section
open scoped Classical
open Shortening

def Numbering.listing {I : Type} (i : Numbering I) (f : I → V) :=
  V.tab (fun k => f (i.ix.symm k))

theorem Numbering.list_bound {I : Type} (i : Numbering I) {f : I → V} {b : ℕ}
    (h : ∀ j, (f j).weight ≤ b) : (i.listing f).weight ≤ 2+i.card*(1+b) :=
  V.tab_weight _ fun _ => h _

variable {X : Type} {A : View X}
    {I : X → Type} {i : (x : X) → Numbering (I x)} {f : (x : X) → I x → V}

theorem Can.listing (hi : NatCan A (fun x => (i x).card))
    (f : (x : X) → I x → V)
    (he : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → I (u y)},
      Access A B u → Elem B (fun y => i (u y)) j → Can B (fun y => f (u y) (j y))) :
    Can A (fun x => (i x).listing (f x)) := by
  apply Can.tab hi
  intro Y B u j a hj
  exact he a (Elem.unindex (fun y => i (u y)) j hj)

theorem Can.fetch (hf : Can A fun x => (i x).listing (f x))
    {v : (x : X) → I x} (hv : Elem A i v) :
    Can A fun x => f x (v x) := by
  apply (Can.tab_get (e:=fun x j => f x ((i x).ix.symm j)) hf (fun x => (i x).ix (v x)) hv.idx).cong
  intro x; rw [Equiv.symm_apply_apply]

theorem BitCan.asEnum {b : X → Bool} (h : BitCan A b) : Elem A (fun _ => Numbering.bool) b := by
  apply h.toNat.cong
  intro x
  cases b x <;> rfl

theorem Elem.asBit {b : X → Bool} (h : Elem A (fun _ => Numbering.bool) b) : BitCan A b := by
  apply Can.cong h.can
  intro x; cases b x <;> rfl

namespace Deck
variable {K : Type} [Field K] (D : Deck K) (r : Numbering K)

def edgeData (j : D.S.J) (b : Bool) :=
  V.pair (D.sites.rep (D.S.code.loc j b))
    (r.mat (coeff D.coord D.coord (D.S.code.output j b)))

def gateData (p : D.S.P) :=
  V.pair (D.sites.rep (D.S.code.atNode p))
    (.pair (r.mat (coeff D.coord (LinearEquiv.refl K _) (D.tag p)))
      ((r.powers 4).listing (fun z => V.bit (decide (D.guard p z)))))

def store :=
  V.pair (.pair (.pair (.num D.sites.card) (.num D.edges.card))
    (.pair (.num D.gates.card) (.num D.d)))
    (.pair (D.edges.listing (fun j => Numbering.bool.listing (D.edgeData r j)))
      (D.gates.listing (D.gateData r)))

def weightBound (i j p d q : ℕ) :=
  let row := 2+d*(1+(q+2))
  let ed := 1+(i+2)+(2+d*(1+row))
  let gate := 1+(i+2)+(1+(2+4*(1+row))+(2+q^4*(1+3)))
  1+(1+(1+(i+2)+(j+2))+(1+(p+2)+(d+2)))+
    (1+(2+j*(1+(2+2*(1+ed))))+(2+p*(1+gate)))

theorem weight : (D.store r).weight ≤
    weightBound D.sites.card D.edges.card D.gates.card D.d r.card := by
  unfold store weightBound
  simp only [V.weight_pair,V.weight_num]
  apply Nat.add_le_add_left
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    apply Numbering.list_bound
    intro j
    apply Numbering.list_bound
    intro b
    unfold edgeData
    rw [V.weight_pair]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right
      (D.sites.ix (D.S.code.loc j b)).isLt.le _) _) (r.mat_bound _)
  · apply Numbering.list_bound
    intro p
    unfold gateData
    rw [V.weight_pair,V.weight_pair]
    apply Nat.add_le_add
    · exact Nat.add_le_add_left (Nat.add_le_add_right (D.sites.ix (D.S.code.atNode p)).isLt.le _) _
    apply Nat.add_le_add
    · exact Nat.add_le_add_left (r.mat_bound _) _
    apply Numbering.list_bound
    intro z; cases decide (D.guard p z) <;> simp [V.bit]

end Deck

theorem Small.deck {n i j p d q : X → ℕ}
    (hi : Small n i) (hj : Small n j) (hp : Small n p) (hd : Small n d) (hq : Small n q) :
    Small n (fun x => Deck.weightBound (i x) (j x) (p x) (d x) (q x)) := by
  have a := Small.const n 1
  have b := Small.const n 2
  have row := b.add (hd.mul (a.add (hq.add b)))
  have ed := (a.add (hi.add b)).add (b.add (hd.mul (a.add row)))
  have gate := (a.add (hi.add b)).add
    ((a.add (b.add ((Small.const _ 4).mul (a.add row)))).add (b.add ((hq.pow 4).mul (Small.const _ (1+3)))))
  have head := (a.add ((a.add (hi.add b)).add (hj.add b))).add ((a.add (hp.add b)).add (hd.add b))
  exact (a.add head).add ((a.add (b.add (hj.mul (a.add (b.add (b.mul (a.add ed))))))).add
    (b.add (hp.mul (a.add gate))))

end
end HardRank
#print axioms HardRank.Deck.weight
#print axioms HardRank.Small.deck
