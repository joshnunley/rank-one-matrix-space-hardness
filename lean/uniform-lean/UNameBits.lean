import UNameRead
namespace HardRank.Named
open Outer.Penalty
open scoped Classical
noncomputable section

def bits (n : ℕ) : Numbering (Bit n) :=
  let e := Numbering.fin n
  let o := Numbering.bool
  e.prod (e.prod (e.prod (o.prod (o.prod o))))

variable {X : Type} {A : View X} {n : X → ℕ}
theorem bit (hn : NatCan A n) {i j k : (x : X) → Fin (n x)} {s t u : X → Bool}
    (hi : NatCan A fun x => (i x).val) (hj : NatCan A fun x => (j x).val)
    (hk : NatCan A fun x => (k x).val) (hs : BitCan A s) (ht : BitCan A t) (hu : BitCan A u) :
    Elem A (fun x => bits (n x)) (fun x => (i x,j x,k x,s x,t x,u x)) := by
  have h8 := hn.mul (A.lit 8)
  unfold bits
  apply Elem.pair (hn.mul h8) (Elem.ofFin i hi)
  apply Elem.pair h8 (Elem.ofFin j hj)
  apply Elem.pair (A.lit 8) (Elem.ofFin k hk)
  apply Elem.pair (A.lit 4) hs.asEnum
  exact Elem.pair (s:=fun _ => Numbering.bool) (A.lit 2) ht.asEnum hu.asEnum

variable {C : X → Named} (h : Can A (fun x => (C x).input))
include h

theorem rowBit (i : (x : X) → Fin (C x).m) (hi : NatCan A fun x => (i x).val) :
    Elem A (fun x => bits ((C x).m*3+1)) (fun x => (C x).row (i x)) := by
  let p := fun (k : Fin 3) (x : X) => (C x).atPos (i x) k
  have hp (k : Fin 3) := pos (C:=C) i hi k
  have hs (k : Fin 3) := (lit h (p k) (hp k)).2
  exact bit (i:=fun x => (p 0 x).succ) (j:=fun x => (p 1 x).succ) (k:=fun x => (p 2 x).succ)
    (slots h).inc (hp 0).inc (hp 1).inc (hp 2).inc (hs 0) (hs 1) (hs 2)

theorem sameBit (i j : (x : X) → Fin ((C x).m*3))
    (hi : NatCan A fun x => (i x).val) (hj : NatCan A fun x => (j x).val) :
    Elem A (fun x => bits ((C x).m*3+1)) (fun x => (C x).same (i x) (j x)) :=
  bit (i:=fun x => (i x).succ) (j:=fun x => (j x).succ) (k:=fun x => (j x).succ)
    (slots h).inc hi.inc hj.inc hj.inc (BitCan.lit A false) (BitCan.lit A true) (BitCan.lit A true)

theorem fresh (b : Bool) :
    Elem A (fun x => bits ((C x).m*3+1)) (fun x => Outer.Input.fresh ((C x).m*3) b) :=
  bit (i:=fun _ => 0) (j:=fun _ => 0) (k:=fun _ => 0)
    (slots h).inc (A.lit 0) (A.lit 0) (A.lit 0) (BitCan.lit A b) (BitCan.lit A b) (BitCan.lit A b)

theorem occursBit {k : (x : X) → Bit ((C x).m*3+1)}
    (hk : Elem A (fun x => bits ((C x).m*3+1)) k) : Test A fun x => (C x).occurs (k x) := by
  have hr : Test A fun x => ∃ i, k x = (C x).row i := by
    apply Test.existsEnum (r:=fun x => Numbering.fin (C x).m) (rows h)
    intro Y B u i a hi
    exact (hk.pull a).eq (rowBit (h.pull a) i hi.toFin)
  have he : Test A fun x => ∃ i, (C x).active i = false := by
    apply Test.existsEnum (r:=fun x => Numbering.fin (C x).m) (rows h)
    intro Y B u i a hi
    exact (live (h.pull a) i hi.toFin).asEnum.eq (BitCan.lit B false).asEnum
  refine hr.or ((he.and ((hk.eq (fresh h false)).or (hk.eq (fresh h true)))).or ?_)
  apply Test.existsEnum (r:=fun x => Numbering.fin ((C x).m*3)) (slots h)
  intro Y B u i a hi
  apply Test.existsEnum (r:=fun y => Numbering.fin ((C (u y)).m*3)) ((slots h).pull a)
  intro Z D v j g hj
  have hv := h.pull (a.trans g)
  have hd := hi.toFin.pull g
  exact (keyEq (lit hv (fun z => i (v z)) hd).1 (lit hv j hj.toFin).1).and
    ((hk.pull (a.trans g)).eq (sameBit hv (fun z => i (v z)) j hd hj.toFin))

theorem convert : Can A (fun x => source (C x).instanceOf) := by
  have hn := (slots h).inc
  have hb := hn.mul (hn.mul (hn.mul (A.lit 8)))
  have ht := Can.listing (i:=fun x => bits ((C x).m*3+1)) hb
    (fun x k => V.bit (decide ((C x).occurs k)))
    (fun a hk => (occursBit (h.pull a) hk).can)
  apply (Can.pair hn ht).cong
  intro x
  simp only [source,instanceOf,V.word,flatten,List.map_ofFn,Numbering.listing,V.tab]
  rfl

end
end HardRank.Named

#print axioms HardRank.Named.convert
