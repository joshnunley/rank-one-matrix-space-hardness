import ULast
import UFinish
namespace HardRank
open Shortening Outer.Parameters
noncomputable section

variable {X : Type} {A : View X} {K : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    {r : (x : X) → Numbering (K x)} {D : (x : X) → Deck (K x)}
    {a : ℕ} {b p q u : X → ℕ} {R : (x : X) → Rule (K x) (q x)} {P : X → Prop}

/-- A step must be executable on every readable family presented to it.
    This quantifier is what allows the same body to run an unbounded number
    of rounds over the full input domain. -/
def Feasible (A : View X) (r : (x : X) → Numbering (K x))
    (R : (x : X) → Rule (K x) (q x)) :=
  ∀ {Y : Type} {B : View Y} {v : Y → X} {d t : Y → ℕ}
    {W : (y : Y) → Deck (K (v y))}, Access A B v → NatCan B d → NatCan B t →
    (∀ y, (W y).d = d y+t y+t y) → (∀ y, 0 < d y) →
    (∀ y, d y+t y+t y ≤ q (v y)) → Readable B (fun y => r (v y)) W →
    Readable B (fun y => r (v y)) (fun y => (R (v y)).step (W y) (d y) (t y))

variable (k : FieldOps A r) (rule : Feasible A r R)
    (sc : ∀ x, Scale a (b x) (p x) (q x) (u x)) (hq : ∀ x, Fintype.card (K x) = q x)
    (hc : NatCan A (fun x => 2 ^ u x))

include k rule sc hq hc in
theorem next_can {Y : Type} {B : View Y} {v : Y → X} {W : (y : Y) → Deck (K (v y))}
    (a' : Access A B v) (hw : ∀ y, (W y).d ≤ Outer.Parameters.limit (p (v y)))
    (h : Readable B (fun y => r (v y)) W) :
    Can B (fun y => (Rule.next a (2^u (v y)) (R (v y)) (W y)).store (r (v y))) := by
  have test := Test.lt ((B.lit (a+8)).mul (hc.pull a')) h.nd
  apply test.split
  · let Z := {y // (a+8) * 2^u (v y) < (W y).d}
    let g := B.access (Subtype.val : Z → Y)
    let c := a'.trans g
    let U := fun z : Z => W z.val
    let C := B.via (Subtype.val : Z → Y)
    let t := fun z => Rule.trim a (U z).d
    let d := fun z => Rule.rest a (U z).d
    have hn := h.nd.pull g
    have ht : NatCan C t := (hn.div (C.lit (8*a))).add (C.lit 5)
    have hd : NatCan C d := (hn.sub ht).sub ht
    have hh (z : Z) := Rule.running (R (v z.val)) (U z) (sc (v z.val)).large.pos
      (sc (v z.val)).large.size_q.1 (rooms (sc (v z.val)) (hq (v z.val))) (hw z.val) z.property
    have he : ∀ z, (U z).d = d z + t z + t z := fun z => (hh z).1
    have hp : ∀ z, 0 < d z := fun z => Nat.zero_lt_of_lt (hh z).2.1.depth
    have hs := rule c hd ht he hp (fun z => (hh z).2.1.degree) (h.pull g)
    apply (hs.store (k.pull c)).cong
    intro z; rw [Rule.next,if_pos z.property]
  · let Z := {y // ¬(a+8) * 2^u (v y) < (W y).d}
    let g := B.access (Subtype.val : Z → Y)
    apply ((h.store (k.pull a')).pull g).cong
    intro z; rw [Rule.next,if_neg z.property]

include k rule sc hq hc in
theorem run (hu : NatCan A u) (hp : NatCan A p)
    (hb : Small A.size (fun x => p x ^ ((a+14)*b x)))
    (hd : Readable A r D) (hs : ∀ x, Seed (D x) a (b x) (p x) (P x)) :
    Readable A r (fun x => Rule.rounds a (2^u x) (R x) (D x) (u x ^ 2)) := by
  let Y (x : X) (i : ℕ) := Rule.rounds a (2^u x) (R x) (D x) i
  let st (x : X) (i : ℕ) := (Y x i).store (r x)
  have bounds (x : X) (i : ℕ) (hi : i < u x ^ 2) :=
    stages (R x) (sc x) (hq x) (hs x) i hi.le
  let cap (x : X) := p x ^ ((a+14)*b x)
  let cost (x : X) := Deck.weightBound (cap x) (cap x) (cap x) (p x ^ 4) (r x).card
  have budget : Small A.size cost := Small.deck hb hb hb (hp.size.pow 4) k.size.size
  have inv : ∀ x i, i < u x ^ 2 → (st x i).weight ≤ cost x := by
    intro x i hi
    obtain ⟨hw,_,_,hcount⟩ := bounds x i hi
    have he : (Y x i).sites.card + (Y x i).edges.card + (Y x i).gates.card ≤ cap x :=
      (Y x i).counts.trans_le hcount
    have hd' : (Y x i).d ≤ p x ^ 4 := hw
    apply ((Y x i).weight (r x)).trans
    unfold cost Deck.weightBound
    dsimp only
    gcongr <;> omega
  apply loadDeck k
  apply Can.iterate (hu.pow 2) st (hd.store k) budget inv
  intro Z B v i g _ ht hi
  have hread : Readable B (fun z => r (v z)) (fun z => Y (v z) (i z)) := loadDeck (k.pull g) ht
  exact next_can k rule sc hq hc g (fun z => (bounds _ _ (hi z)).1) hread

theorem rank_reduction {K : Instance → Type} [∀ z, Field (K z)] [∀ z, Fintype (K z)]
    {r : (z : Instance) → Numbering (K z)} {D : (z : Instance) → Deck (K z)}
    {F : Type} [Field F] [Finite F] {w : ℕ} (enc : F ↪ (Fin w → Bool))
    {ε : ℝ} (he : 0 < ε) (hu : ε < 1) (ha : 1 ≤ a) (ha' : 40 ≤ (a:ℝ)*ε)
    {R : (z : Instance) → Rule (K z) (primes (index a (z.vars^a))).2}
    (hq : ∀ z, Fintype.card (K z) = (primes (index a (z.vars^a))).2)
    (hk : FieldOps inputs r) (hr : Feasible inputs r R)
    (hd : Readable inputs r D)
    (hs : ∀ z, let u := index a (z.vars^a)
              Seed (D z) a (base u) (primes u).1 (Sat z)) :
    Explicit enc ε := by
  let u (z : Instance) := index a (z.vars^a)
  have hv : NatCan inputs Instance.vars := inputs.arg.left
  obtain ⟨h1,_,h2,h3,_,_,h4⟩ := scales_can (hv.pow a) ha
  have sc (z : Instance) : Scale a (base (u z)) (primes (u z)).1 (primes (u z)).2 (u z) :=
    (search ha (z.vars^a)).1
  exact explicit_of_deck F enc he hu ha ha'
    (fun z => last (R z) (sc z) (hq z) (hs z)) hk.size (run hk hr sc hq h2 h1 h3 h4.size hd hs)

end
end HardRank
#print axioms HardRank.run
#print axioms HardRank.rank_reduction
