import UWeight
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section

section
variable {T Q : Type} [Field T] [Field Q] {b s : ℕ}

def address (r : Numbering T) (hb : 0 < b) (hr : b ≤ r.card) (hs : s ≤ b ^ b) :
    Address T (Fin s) b := by
  letI : NeZero b := ⟨hb.ne'⟩
  exact {
    symbols := {
      toFun := fun i => r.ix.symm ⟨i.val,i.isLt.trans_le hr⟩
      inj' := fun _ _ he => Fin.ext (congrArg (fun w : Fin r.card => w.val) (r.ix.symm.injective he)) }
    word := {
      toFun := fun i => (Numbering.fin b).digits b i.val
      inj' := by
        intro i j e
        let f : Fin s → Fin ((Numbering.fin b).card ^ b) :=
          fun k => ⟨k.val,k.isLt.trans_le hs⟩
        have he : f i = f j := (Numbering.fin b).digits_inj b e
        exact Fin.ext (congrArg (fun w : Fin ((Numbering.fin b).card ^ b) => w.val) he) }
    pos := finProdFinEquiv }

def embed (r : Numbering T) (s : Numbering Q) (he : r.card ≤ s.card) : T ↪ Q where
  toFun t := s.ix.symm ⟨(r.ix t).val,(r.ix t).isLt.trans_le he⟩
  inj' := fun _ _ e => r.ix.injective (Fin.ext (congrArg (fun w : Fin s.card => w.val) (s.ix.symm.injective e)))

def decode (r : Numbering T) (s : Numbering Q) (q : Q) : T :=
  r.ix.symm ⟨(s.ix q).val % r.card,Nat.mod_lt _ r.pos⟩

omit [Field Q] in
theorem cancel (r : Numbering T) (s : Numbering Q) (he : r.card ≤ s.card) :
    Function.LeftInverse (decode r s) (embed r s he) := by
  intro t
  apply r.ix.injective
  apply Fin.ext
  change (r.ix (r.ix.symm ⟨(s.ix (s.ix.symm ⟨(r.ix t).val,(r.ix t).isLt.trans_le he⟩)).val % r.card,_⟩)).val = _
  simp [Nat.mod_eq_of_lt (r.ix t).isLt]

end

variable {X : Type} {A : View X} {T : X → Type} [∀ x, Field (T x)]
    {r : (x : X) → Numbering (T x)} {b h : X → ℕ}
variable {z : X → Instance}

theorem book (H : Shape A r b h) (hz : Can A (fun x => source (z x)))
    (hc : ∀ x, 0 < b x) (hr : ∀ x, b x ≤ (r x).card) (hs : ∀ x, (z x).vars ≤ b x ^ b x) :
    Book A r b h z (fun x => address (r x) (hc x) (hr x) (hs x)) := by
  refine ⟨H,hz,fun _ => rfl,?_,?_⟩
  · intro Y B u j a hj
    exact Elem.unindex (fun y => r (u y))
      (fun y => ⟨(j y).val,(j y).isLt.trans_le (hr (u y))⟩) hj
  intro Y B u v j a hv hj
  let : ∀ y, NeZero (b (u y)) := fun y => ⟨(hc (u y)).ne'⟩
  have hb := H.base.pull a
  have ht : Small B.size (fun y => b (u y) ^ b (u y)) :=
    (H.grid.size.pull a).size.le fun y => (Nat.pow_le_pow_left (hr (u y)) _).trans
      (Nat.pow_le_pow_right (r (u y)).pos (by omega))
  exact ((can_digits (e:=fun y => Numbering.fin (b (u y))) hb hb ht hv).get j hj).toFin

variable {Q : X → Type} [∀ x, Field (Q x)] [∀ x, Fintype (T x)] [∀ x, Fintype (Q x)]
    {s : (x : X) → Numbering (Q x)} {E : (x : X) → Address (T x) (Fin (z x).vars) (b x)}

omit [∀ x, Fintype (Q x)] in
theorem visible (H : Book A r b h z E) (k : FieldOps A s)
    (he : ∀ x, (r x).card ≤ (s x).card) :
    Frame.Visible A r s (fun x => frame (E x) (clauses (z x)) (r x)
      (embed (r x) (s x) (he x)) (decode (r x) (s x)) (cancel (r x) (s x) (he x)) (h x)) := by
  refine ⟨H.ft,k,H.grid.ns,H.grid.ne,H.views,H.checks,H.size,H.imageWidth,?_,?_,?_,?_,?_,?_⟩
  · intro Y B u v a hv
    exact Elem.unindex (fun y => s (u y))
      (fun y => ⟨((r (u y)).ix (v y)).val,((r (u y)).ix (v y)).isLt.trans_le (he (u y))⟩) hv.idx
  · intro Y B u v a hv
    exact Elem.unindex (fun y => r (u y))
      (fun y => ⟨_,Nat.mod_lt ((s (u y)).ix (v y)).val (r (u y)).pos⟩)
      (hv.idx.mod (H.ft.size.pull a))
  · intro Y B u j c a hj hc
    exact (H.grid.pull a).loc (l:=j) hj hc
  · intro Y B u j c a hj hc
    exact (H.grid.pull a).which (l:=j) hj hc
  · intro Y B u i l j a hi hl hj
    exact (H.pull a).weight (p:=i) (l:=l) (j:=j) hj hi hl
  · intro Y B u i p w a hi hp hw
    exact (H.pull a).accepts (p:=i) (l:=p) (w:=w) hw hi hp

end
end HardRank.Start

#print axioms HardRank.Start.book
#print axioms HardRank.Start.visible
