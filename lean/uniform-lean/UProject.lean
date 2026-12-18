import UMatrix
import UElim

namespace HardRank
open Matrix Elim

variable {X : Type} {A : View X} {K : X → Type} [∀ x, Field (K x)]
    {e : (x : X) → Numbering (K x)} {m n : X → ℕ}
    {H : (x : X) → Matrix (Fin (m x)) (Fin (n x)) (K x)}
    {P : (x : X) → Sq (K x) (n x)} {v : (x : X) → Vec (K x) (n x)}

theorem Test.finEq (i j : (x : X) → Fin (n x))
    (hi : NatCan A fun x => (i x).val) (hj : NatCan A fun x => (j x).val) :
    Test A (fun x => i x = j x) :=
  (Test.eq hi hj).cong fun _ => Fin.ext_iff.symm

namespace FieldOps

theorem identity (h : FieldOps A e) (hn : NatCan A n) :
    Mat A e (fun x => (1 : Sq (K x) (n x))) := by
  apply Mat.tab hn hn
  intro Y B u i j a hi hj
  exact ((Test.finEq i j hi hj).iteElem (h.one.pull a) (h.zero.pull a)).cong
    fun y => one_apply.symm

theorem vecMul (h : FieldOps A e) (hn : NatCan A n) (hv : Vector A e v) (hp : Mat A e P)
    (j : (x : X) → Fin (n x)) (hj : NatCan A fun x => (j x).val) :
    Elem A e (fun x => (v x ᵥ* P x) (j x)) := by
  apply h.sum hn (fun x i => v x i * P x i (j x))
  intro Y B u i a hi
  exact (h.pull a).mul ((hv.pull a).get i hi)
    ((hp.pull a).get i (fun y => j (u y)) hi (hj.pull a))

theorem pivot (h : FieldOps A e) (hn : NatCan A n) (hv : Vector A e v) (hp : Mat A e P)
    (k : (x : X) → Fin (n x)) (hk : NatCan A fun x => (k x).val) :
    Mat A e (fun x => Elim.pivot (P x) (v x) (k x)) := by
  have hz := h.inv (h.vecMul hn hv hp k hk)
  apply Mat.tab hn hn
  intro Y B u i j a hi hj
  have s := h.pull a
  exact s.sub ((hp.pull a).get i j hi hj)
    (s.mul ((hp.pull a).get i (fun y => k (u y)) hi (hk.pull a))
      (s.mul (hz.pull a) (s.vecMul (hn.pull a) (hv.pull a) (hp.pull a) j hj)))

theorem scan (h : FieldOps A e) (hn : NatCan A n) (hv : Vector A e v) (hp : Mat A e P) :
    Mat A e (fun x => Elim.scan (P x) (v x) (n x)) := by
  apply Mat.iterate hn hn hn h.size (fun x => Elim.scan (P x) (v x)) hp
  intro Y B u i a hi hs hlt
  have hz := (h.pull a).pivot (hn.pull a) (hv.pull a) hs (fun y => ⟨i y,hlt y⟩) hi
  apply hz.can.cong
  intro y
  simp only [Elim.scan,dif_pos (hlt y)]

theorem reduce (h : FieldOps A e) (hm : NatCan A m) (hn : NatCan A n) (hh : Mat A e H) :
    Mat A e (fun x => Elim.reduce (H x) (m x)) := by
  apply Mat.iterate hn hn hm h.size (fun x => Elim.reduce (H x)) (h.identity hn)
  intro Y B u i a hi hs hlt
  have hz := (h.pull a).scan (hn.pull a) ((hh.pull a).row (fun y => ⟨i y,hlt y⟩) hi) hs
  apply hz.can.cong
  intro y
  simp only [Elim.reduce,dif_pos (hlt y)]

end FieldOps
end HardRank
#print axioms HardRank.FieldOps.reduce
