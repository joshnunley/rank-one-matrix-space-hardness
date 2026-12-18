import UVisible
namespace HardRank
open Shortening Transport TableCode CrossField
open scoped Classical
noncomputable section
namespace Frame
variable {X : Type} {A : View X}
    {T Q : X → Type} [∀ x, Field (T x)] [∀ x, Field (Q x)]
    {r : (x : X) → Numbering (T x)} {s : (x : X) → Numbering (Q x)}
    {W : (x : X) → Frame (T x) (Q x)}

def Stored (A : View X) (s : (x : X) → Numbering (Q x)) (W : (x : X) → Frame (T x) (Q x))
    (v : (x : X) → (W x).Values) :=
  Can A (fun x => (W x).cells.listing (fun j => (s x).rep (v x j)))

variable {v : (x : X) → (W x).Values}

theorem Stored.get (hv : Stored A s W v) {j : (x : X) → (W x).Slots}
    (hj : Elem A (fun x => (W x).cells) j) : Elem A s (fun x => v x (j x)) :=
  Can.fetch (f:=fun x j => (s x).rep (v x j)) (i:=fun x => (W x).cells) hv hj

theorem Stored.pull {Y : Type} {B : View Y} {u : Y → X} (hv : Stored A s W v) (a : Access A B u) :
    Stored B (fun y => s (u y)) (fun y => W (u y)) (fun y => v (u y)) := by
  unfold Stored at hv
  exact hv.pull a

theorem Stored.raw (hv : Stored A s W v) (i : (x : X) → Fin (W x).n)
    (hi : NatCan A (fun x => (i x).val)) : Elem A s (fun x => v x (.inl (i x))) :=
  hv.get (j:=fun x => .inl (i x)) hi

theorem Stored.read (hv : Stored A s W v) (hn : NatCan A (fun x => (W x).n))
    {l : (x : X) → (W x).Rows} (hl : Elem A (fun x => (W x).rows) l)
    (j : (x : X) → Fin ((W x).n+1)) (hj : NatCan A (fun x => (j x).val)) :
    Elem A s (fun x => v x (.inr (l x,j x))) :=
  hv.get (j:=fun x => .inr (l x,j x))
    (Elem.inr (r:=fun x => Numbering.fin (W x).n) hn
      (Elem.pair (s:=fun x => Numbering.fin ((W x).n+1)) hn.inc hl (Elem.ofFin j hj)))

namespace Visible
variable (h : Visible A r s W)
include h

variable {g : (x : X) → (W x).Rules}

theorem tags (hg : Elem A (fun x => (W x).rules) g) (hv : Stored A s W v) :
    Vector A s (fun x => (W x).tag (g x) (v x)) := by
  refine h.ruleCases hg (fun x p => (s x).vec ((W x).tag p (v x))) ?_ ?_ ?_ ?_
  · intro Y B u j a hj
    exact Vector.fixed (fun y (_ : Fin 4) => v (u y) (.inl (j y)))
      (fun _ => (hv.pull a).raw j hj)
  · intro Y B u l a hl
    exact Vector.fixed (fun y (_ : Fin 4) => v (u y) (.inr (l y,0)))
      (fun _ => (hv.pull a).read (h.n.pull a) hl (fun _ => 0) (B.lit 0))
  · intro Y B u l j a hl hj
    have h' := hv.pull a
    have hn := h.n.pull a
    refine Vector.fixed (fun y => (W (u y)).tag (.inl (.inr (.inr (l y,j y)))) (v (u y))) ?_
    intro k
    fin_cases k
    · exact h'.read hn hl (fun y => (j y).succ) hj.inc
    · exact h'.read hn hl (fun y => (j y).castSucc) hj
    · exact h'.raw j hj
    · exact h.fq.zero.pull a
  · intro Y B u p a hp
    refine Vector.fixed (fun y => (W (u y)).tag (.inr (p y)) (v (u y))) ?_
    intro k
    have hl : Elem B (fun y => (W (u y)).rows) (fun y => .inr (p y,k)) := by
      unfold rows
      apply Elem.inr ((h.nz.mul h.m).pull a)
      apply Elem.pair (B.lit 4) hp
      exact B.lit k.val
    exact (hv.pull a).read (h.n.pull a) hl (fun _ => Fin.last _) (h.n.pull a)

theorem guards {i : (x : X) → (W x).I} {z : (x : X) → Tag (Q x)}
    (hi : Elem A (fun x => (W x).sites) i) (hg : Elem A (fun x => (W x).rules) g)
    (hz : Vector A s z) : Test A (fun x => (W x).guard (i x) (g x) (z x)) := by
  have h0 := hz.get (fun _ => 0) (A.lit 0)
  apply Test.of_decide
  refine h.ruleCases hg (fun x p => V.bit (decide ((W x).guard (i x) p (z x)))) ?_ ?_ ?_ ?_
  · intro Y B u j a hj
    exact Test.can (P:=fun y => (W (u y)).guard (i (u y)) (.inl (.inl (j y))) (z (u y)))
      ((h.up a (h.down a (h0.pull a))).eq (h0.pull a))
  · intro Y B u l a hl
    exact Test.can (P:=fun y => (W (u y)).guard (i (u y)) (.inl (.inr (.inl (l y)))) (z (u y)))
      ((h0.pull a).eq (h.up a (h.ft.zero.pull a)))
  · intro Y B u l j a hl hj
    have h1 := h.down a ((hz.get (fun _ => 1) (A.lit 1)).pull a)
    have h2 := h.down a ((hz.get (fun _ => 2) (A.lit 2)).pull a)
    have ht := h.weight (j:=j) a (hi.pull a) hl hj
    have k := h.ft.pull a
    exact Test.can (P:=fun y => (W (u y)).guard (i (u y))
      (.inl (.inr (.inr (l y,j y)))) (z (u y)))
      ((h0.pull a).eq (h.up a (k.add h1 (k.mul h2 ht))))
  · intro Y B u p a hp
    have ht : Vector B (fun y => r (u y)) (fun y => (W (u y)).down ∘ z (u y)) :=
      Vector.fixed _ fun k => h.down a ((hz.get (fun _ => k) (A.lit k.val)).pull a)
    exact Test.can (P:=fun y => (W (u y)).guard (i (u y)) (.inr (p y)) (z (u y)))
      (h.accept a (hi.pull a) hp ht)

end Visible
end Frame
end
end HardRank

#print axioms HardRank.Frame.Visible.tags
#print axioms HardRank.Frame.Visible.guards
