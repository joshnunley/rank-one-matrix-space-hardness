import UAccumulate
namespace HardRank
open Shortening Transport TableCode CrossField
open scoped Classical
noncomputable section

theorem Vector.fixed {X : Type} {A : View X} {K : X → Type}
    {r : (x : X) → Numbering (K x)} {n : ℕ} (v : (x : X) → Fin n → K x)
    (h : ∀ j : Fin n, Elem A r (fun x => v x j)) : Vector A r v := by
  induction n with
  | zero => exact A.lit 0
  | succ n ih =>
    have ht := ih (fun x j => v x j.succ) (fun j => h j.succ)
    apply ((h 0).can.pair ht.can).cong
    intro x
    simp only [Numbering.vec,V.tab,List.ofFn_succ,V.list]

namespace Frame
variable {X : Type} {A : View X}
    {T Q : X → Type} [∀ x, Field (T x)] [∀ x, Field (Q x)]
    {r : (x : X) → Numbering (T x)} {s : (x : X) → Numbering (Q x)}
    {W : (x : X) → Frame (T x) (Q x)}

structure Visible (A : View X) (r : (x : X) → Numbering (T x))
    (s : (x : X) → Numbering (Q x)) (W : (x : X) → Frame (T x) (Q x)) : Prop where
  ft : FieldOps A r
  fq : FieldOps A s
  ni : NatCan A fun x => (W x).sites.card
  nj : NatCan A fun x => (W x).edges.card
  nz : NatCan A fun x => (W x).views.card
  np : NatCan A fun x => (W x).tests.card
  n : NatCan A fun x => (W x).n
  m : NatCan A fun x => (W x).m
  up : ∀ {Y : Type} {B : View Y} {u : Y → X} {v : (y : Y) → T (u y)}, Access A B u →
    Elem B (fun y => r (u y)) v → Elem B (fun y => s (u y)) (fun y => (W (u y)).up (v y))
  down : ∀ {Y : Type} {B : View Y} {u : Y → X} {v : (y : Y) → Q (u y)}, Access A B u →
    Elem B (fun y => s (u y)) v → Elem B (fun y => r (u y)) (fun y => (W (u y)).down (v y))
  loc : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (W (u y)).J} {b : Y → Bool},
    Access A B u → Elem B (fun y => (W (u y)).edges) j → BitCan B b →
    Elem B (fun y => (W (u y)).sites) (fun y => (W (u y)).loc (j y) (b y))
  which : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → (W (u y)).J} {b : Y → Bool},
    Access A B u → Elem B (fun y => (W (u y)).edges) j → BitCan B b →
    Elem B (fun y => (W (u y)).views) (fun y => (W (u y)).which (j y) (b y))
  weight : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : (y : Y) → (W (u y)).I}
    {l : (y : Y) → (W (u y)).Rows} {j : (y : Y) → Fin (W (u y)).n},
    Access A B u → Elem B (fun y => (W (u y)).sites) i → Elem B (fun y => (W (u y)).rows) l →
    NatCan B (fun y => (j y).val) →
    Elem B (fun y => r (u y)) (fun y => (W (u y)).weight (i y) (l y) (j y))
  accept : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : (y : Y) → (W (u y)).I}
    {p : (y : Y) → (W (u y)).P} {z : (y : Y) → Tag (T (u y))},
    Access A B u → Elem B (fun y => (W (u y)).sites) i →
    Elem B (fun y => (W (u y)).tests) p → Vector B (fun y => r (u y)) z →
    Test B (fun y => (W (u y)).accept (i y) (p y) (z y))

namespace Visible
variable (h : Visible A r s W)
include h

theorem pull {Y : Type} {B : View Y} {u : Y → X} (a : Access A B u) :
    Visible B (fun y => r (u y)) (fun y => s (u y)) (fun y => W (u y)) where
  ft := h.ft.pull a
  fq := h.fq.pull a
  ni := h.ni.pull a
  nj := h.nj.pull a
  nz := h.nz.pull a
  np := h.np.pull a
  n := h.n.pull a
  m := h.m.pull a
  up b := h.up (a.trans b)
  down b := h.down (a.trans b)
  loc b := h.loc (a.trans b)
  which b := h.which (a.trans b)
  weight b := h.weight (a.trans b)
  accept b := h.accept (a.trans b)

theorem nr : NatCan A (fun x => (W x).rows.card) :=
  (h.nz.mul h.m).add (h.np.mul (A.lit 4))

theorem nc : NatCan A (fun x => (W x).cells.card) := h.n.add (h.nr.mul h.n.inc)

theorem ng : NatCan A (fun x => (W x).rules.card) :=
  (h.nc.add h.np).cong fun x => (W x).rules_card.symm

theorem ruleCases {g : (x : X) → (W x).Rules} (hg : Elem A (fun x => (W x).rules) g)
    (f : (x : X) → (W x).Rules → V)
    (input : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : (y : Y) → Fin (W (u y)).n},
      Access A B u → NatCan B (fun y => (j y).val) →
      Can B (fun y => f (u y) (.inl (.inl (j y)))))
    (first : ∀ {Y : Type} {B : View Y} {u : Y → X} {l : (y : Y) → (W (u y)).Rows},
      Access A B u → Elem B (fun y => (W (u y)).rows) l →
        Can B (fun y => f (u y) (.inl (.inr (.inl (l y))))))
    (next : ∀ {Y : Type} {B : View Y} {u : Y → X} {l : (y : Y) → (W (u y)).Rows}
      {j : (y : Y) → Fin (W (u y)).n},
      Access A B u → Elem B (fun y => (W (u y)).rows) l → NatCan B (fun y => (j y).val) →
      Can B (fun y => f (u y) (.inl (.inr (.inr (l y,j y))))))
    (last : ∀ {Y : Type} {B : View Y} {u : Y → X} {p : (y : Y) → (W (u y)).P},
      Access A B u → Elem B (fun y => (W (u y)).tests) p →
      Can B (fun y => f (u y) (.inr (p y)))) :
    Can A (fun x => f x (g x)) := by
  unfold Frame.rules at hg
  refine Can.sumCases (h.n.add (h.nr.add (h.nr.mul h.n))) hg f ?_ last
  intro Y B u t a ht
  refine Can.sumCases (h.n.pull a) ht (fun y p => f (u y) (.inl p)) ?_ ?_
  · intro Z C v j b hj; exact input (j:=j) (a.trans b) hj.toFin
  intro Z C v p b hp
  let c := a.trans b
  refine Can.sumCases (h.nr.pull c) hp (fun z w => f (u (v z)) (.inl (.inr w))) ?_ ?_
  · intro R E w l d hl; exact first (c.trans d) hl
  intro R E w pair d he
  obtain ⟨hl,hj⟩ := Elem.unpair (h.n.pull (c.trans d)) he
  exact next (j:=fun z => (pair z).2) (c.trans d) hl hj.toFin

end Visible
end Frame
end
end HardRank

#print axioms HardRank.Frame.Visible.ruleCases
