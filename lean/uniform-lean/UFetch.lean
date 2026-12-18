import UShape
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section
variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {b h : X → ℕ}
namespace Shape
variable (H : Shape A r b h)
include H

variable {j : (x : X) → Fin (Outer.size (b x) (h x))} (hj : NatCan A (fun x => (j x).val))
    {l : (x : X) → RowId (b x)} (hl : Elem A (fun x => rowIds (b x)) l)
    {k : (x : X) → Power (b x)} (hk : NatCan A (fun x => (k x).val))
    {u : (x : X) → Fin (digitsWidth (b x) (h x) + (degree (b x)+1)*h x)}
    (hu : NatCan A (fun x => (u x).val))

include hj hl hk in
theorem oriented {c : X → Bool} (hc : BitCan A c)
    {i : (x : X) → Power (b x)} (hi : NatCan A (fun x => (i x).val)) :
    Vector A r (fun x => coefs (digitsWidth (b x) (h x) + (degree (b x)+1)*h x)
      (orient (c x) (unit (T x) (b x) (h x) (j x)) (l x) (k x) (i x))) := by
  have ht := H.unitVec (j:=j) hj hl i k hi hk
  have hf := H.unitVec (j:=j) hj hl k i hk hi
  exact Can.bitCases hc (fun x d => (r x).vec (coefs
    (digitsWidth (b x) (h x) + (degree (b x)+1)*h x)
    (orient d (unit (T x) (b x) (h x) (j x)) (l x) (k x) (i x))))
      (H.ft.extend H.out H.width (fun _ => Nat.succ_pos _) hf)
      (H.ft.extend H.out H.width (fun _ => Nat.succ_pos _) ht)

include hj hl hk hu in
theorem output {c : X → Bool} (hc : BitCan A c) {t : (x : X) → T x} (ht : Elem A r t) :
    Elem A r (fun x => Outer.output (h x) (c x) (t x)
      (unit (T x) (b x) (h x) (j x)) (l x) (k x) (u x)) := by
  let f (x : X) (i : Power (b x)) :=
    orient (c x) (unit (T x) (b x) (h x) (j x)) (l x) (k x) i
  have hs : Elem A r (fun x => ∑ i : Power (b x),
      (f x i * node (h x) (t x) ^ i.val).coeff (u x).val) := by
    apply H.ft.sum H.deg.inc
    intro Y B w i a hi
    have G := H.pull a
    have ho := G.oriented (j:=fun y => j (w y)) (k:=fun y => k (w y))
      (i:=i) (hj.pull a) (hl.pull a) (hk.pull a) (hc.pull a) hi
    have hq := G.ft.shift (f:=fun y => f (w y) (i y))
      G.out (G.depth.mul hi) (ht.pull a) ho
    apply (hq.get (fun y => u (w y)) (hu.pull a)).cong
    intro y; simp only [coefs,node,pow_mul]
  apply hs.cong
  intro x
  exact (Polynomial.finsetSum_coeff Finset.univ (fun i : Power (b x) =>
    f x i * node (h x) (t x) ^ i.val) (u x).val).symm

include hj hl hk hu in
theorem fetch {z : (x : X) → Outer.View (T x)}
    (hz : Elem A (fun x => Start.views (r x)) z) :
    Elem A r (fun x => Outer.fetch (b x) (h x) (z x)
      (unit (T x) (b x) (h x) (j x)) (l x) (k x) (u x)) := by
  unfold Start.views at hz
  refine Can.optCases hz (fun x d => (r x).rep (Outer.fetch (b x) (h x) d
    (unit (T x) (b x) (h x) (j x)) (l x) (k x) (u x))) ?_ ?_
  · have hv := H.unitVec (j:=j) hj hl k (fun _ => 0) hk (A.lit 0)
    exact (H.ft.extend H.out H.width (fun _ => Nat.succ_pos _) hv).get u hu
  intro Y B w ct a hct
  obtain ⟨hc,ht⟩ := Elem.unpair (H.ft.size.pull a) hct
  exact (H.pull a).output (j:=fun y => j (w y)) (k:=fun y => k (w y)) (u:=fun y => u (w y))
    (hj.pull a) (hl.pull a) (hk.pull a) (hu.pull a) hc.asBit ht

include hj in
theorem component {z : (x : X) → Outer.View (T x)} {d : (x : X) → Fin (Outer.imageWidth (b x) (h x))}
    (hz : Elem A (fun x => Start.views (r x)) z) (hd : NatCan A (fun x => (d x).val)) :
    Elem A r (fun x => image (T x) (b x) (h x)
      (Outer.fetch (b x) (h x) (z x) (unit (T x) (b x) (h x) (j x))) (d x)) := by
  let c (x : X) := (components (b x) (h x)).ix.symm (d x)
  have hc : Elem A (fun x => components (b x) (h x)) c :=
    Elem.unindex (fun x => components (b x) (h x)) d hd
  unfold components at hc
  obtain ⟨hl,hp⟩ := Elem.unpair (H.deg.inc.mul H.out) hc
  obtain ⟨hk,hu⟩ := Elem.unpair H.out hp
  exact H.fetch (j:=j) (k:=fun x => (c x).2.1) (u:=fun x => (c x).2.2)
    hj hl hk.toFin hu.toFin hz

end Shape
end
end HardRank.Start

#print axioms HardRank.Start.Shape.component
