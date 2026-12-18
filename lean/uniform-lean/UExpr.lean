import UBlankCan
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section
variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {b h : X → ℕ}
variable {z : X → Instance} {E : (x : X) → Address (T x) (Fin (z x).vars) (b x)}
namespace Book
variable (H : Book A r b h z E)
include H

variable {w : (x : X) → Tag (T x)} (hw : Vector A r w)
include hw

theorem bad (s : Bool) (i : Fin 4) :
    Elem A r (fun x => Outer.bad s (w x i)) := by
  have hv := hw.get (fun _ => i) (A.lit i.val)
  cases s
  · exact hv
  · exact H.ft.sub H.ft.one hv

theorem expr {v : (x : X) → Cube (T x) (3*b x)}
    (hv : Elem A (fun x => cubes (r x) (3*b x)) v)
    {t : (x : X) → T x} (ht : Elem A r t) {j : X → Eqn} (hj : Elem A (fun _ => equations) j) :
    Elem A r (fun x => (E x).expression (clauses (z x)) (evaluate (h x) (v x) (t x))
      (j x) (fun i => w x i.castSucc)) := by
  have h0 := hw.get (fun _ => 0) (A.lit 0)
  have h1 := hw.get (fun _ => 1) (A.lit 1)
  have h2 := hw.get (fun _ => 2) (A.lit 2)
  have hd := H.selectValue hv ht (fun _ => Outer.diag) (fun a => (H.pull a).diag)
  refine Can.fixedCases hj (fun x k => (r x).rep ((E x).expression (clauses (z x))
    (evaluate (h x) (v x) (t x)) k (fun i => w x i.castSucc))) ?_
  intro k
  cases k with
  | boolean => exact H.ft.mul h0 (H.ft.sub h0 H.ft.one)
  | agree₂ => exact H.ft.mul hd (H.ft.sub h0 h1)
  | agree₃ => exact H.ft.mul hd (H.ft.sub h0 h2)
  | clause s t u =>
    have hc := H.selectValue hv ht (fun x => Outer.uses (clauses (z x)) s t u)
      (fun a => (H.pull a).uses s t u)
    exact H.ft.mul (H.ft.mul (H.ft.mul hc (H.bad hw s 0)) (H.bad hw t 1)) (H.bad hw u 2)

theorem accepts {p : (x : X) → Site (T x) (3*b x)}
    (hp : Elem A (fun x => sites (r x) (3*b x)) p)
    {l : (x : X) → Check (T x) (b x) (h x)}
    (hl : Elem A (fun x => checks (r x) (b x) (h x)) l) :
    Test A (fun x => accept (E x) (clauses (z x)) (h x) (p x) (l x) (w x)) := by
  let f := fun (x : X) (j : Check (T x) (b x) (h x)) =>
    accept (E x) (clauses (z x)) (h x) (p x) j (w x)
  unfold checks at hl
  apply Test.of_decide
  refine Can.sumCases H.size hl (fun x j => V.bit (decide (f x j))) ?_ ?_
  · intro Y B u c a hc
    have he := (hw.get (fun _ => 0) (A.lit 0)).eq H.ft.zero
    exact verdict (P:=fun y => f (u y) (.inl (c y)))
      (((H.pull a).blankTest (hp.pull a) hc).implies (he.pull a))
  intro Y B u jt a hjt
  obtain ⟨hj,ht⟩ := Elem.unpair (H.ft.size.pull a) hjt
  obtain ⟨hb,hv⟩ := H.grid.coords hp
  have hnone := hb.eq (Elem.none A (fun x => axes (3*b x)))
  have he := (H.pull a).expr (hw.pull a) (hv.pull a) ht hj
  have hg := H.ft.pull a
  have h3 := (hw.get (fun _ => 3) (A.lit 3)).pull a
  exact verdict (P:=fun y => f (u y) (.inr (jt y)))
    ((hnone.pull a).implies ((hg.sub he h3).eq hg.zero))

end Book
end
end HardRank.Start

#print axioms HardRank.Start.Book.accepts
