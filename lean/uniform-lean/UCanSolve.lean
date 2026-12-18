import USolve
import UCoord

namespace HardRank
open Elim Matrix
variable {X : Type} {A : View X} {K : X → Type}
    {r : (x : X) → Numbering (K x)} {m n k : X → ℕ}
    {v a : (x : X) → Vec (K x) (n x)} {z : (x : X) → K x}
    {P : (x : X) → Sq (K x) (n x)}
    {H : (x : X) → Matrix (Fin (m x)) (Fin (n x)) (K x)}
    {y : (x : X) → Vec (K x) (m x)}

theorem Vector.cong {w : (x : X) → Vec (K x) (n x)} (h : Vector A r v)
    (e : ∀ x, v x = w x) : Vector A r w := by
  rw [← funext e]; exact h

theorem Vector.iterate (hn : NatCan A n) (hk : NatCan A k)
    (hcard : NatCan A (fun x => (r x).card))
    (st : (x : X) → ℕ → Vec (K x) (n x)) (hz : Vector A r fun x => st x 0)
    (step : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : Y → ℕ}, Access A B u → NatCan B i →
      Vector B (fun y => r (u y)) (fun y => st (u y) (i y)) → (∀ y, i y < k (u y)) →
      Vector B (fun y => r (u y)) (fun y => st (u y) (i y+1))) :
    Vector A r (fun x => st x (k x)) := by
  have b := (A.lit 2).add (hn.mul ((A.lit 1).add (hcard.add (A.lit 2))))
  exact Can.iterate hk (fun x i => (r x).vec (st x i)) hz.can b.size
    (fun x _ _ => (r x).vec_bound _) step

namespace FieldOps
variable [∀ x, Field (K x)]

theorem vzero (h : FieldOps A r) (hn : NatCan A n) :
    Vector A r (fun x => (0 : Vec (K x) (n x))) := by
  apply Vector.tab hn
  intro Y B u _ a _
  exact h.zero.pull a

theorem vadd (h : FieldOps A r) (hn : NatCan A n) (ha : Vector A r a) (hv : Vector A r v) :
    Vector A r (fun x => a x + v x) := by
  apply Vector.tab hn
  intro Y B u i b hi
  exact (h.pull b).add ((ha.pull b).get i hi) ((hv.pull b).get i hi)

theorem vsub (h : FieldOps A r) (hn : NatCan A n) (ha : Vector A r a) (hv : Vector A r v) :
    Vector A r (fun x => a x - v x) := by
  apply Vector.tab hn
  intro Y B u i b hi
  exact (h.pull b).sub ((ha.pull b).get i hi) ((hv.pull b).get i hi)

theorem smul (h : FieldOps A r) (hn : NatCan A n) (hz : Elem A r z) (hv : Vector A r v) :
    Vector A r (fun x => z x • v x) := by
  apply Vector.tab hn
  intro Y B u i b hi
  exact (h.pull b).mul (hz.pull b) ((hv.pull b).get i hi)

theorem dot (h : FieldOps A r) (hn : NatCan A n) (ha : Vector A r a) (hv : Vector A r v) :
    Elem A r (fun x => a x ⬝ᵥ v x) := by
  apply h.sum hn (fun x i => a x i * v x i)
  intro Y B u i b hi
  exact (h.pull b).mul ((ha.pull b).get i hi) ((hv.pull b).get i hi)

theorem sweep (h : FieldOps A r) (hn : NatCan A n)
    (hp : Mat A r P) (ha : Vector A r a) (hz : Elem A r z) (hv : Vector A r v) :
    Vector A r (fun x => Elim.sweep (P x) (a x) (z x) (v x) (n x)) := by
  apply Vector.iterate hn hn h.size (fun x => Elim.sweep (P x) (a x) (z x) (v x)) hv
  intro Y B u i b hi hs hlt
  let j (y : Y) : Fin (n (u y)) := ⟨i y,hlt y⟩
  have g := h.pull b
  have m := hn.pull b
  have he := g.sub (hz.pull b) (g.dot m (ha.pull b) hs)
  have hf := g.inv (g.vecMul m (ha.pull b) (hp.pull b) j hi)
  have hc : Vector B (fun y => r (u y)) (fun y => (P (u y)).col (j y)) := by
    apply Vector.tab m
    intro Z C t k c hk
    exact (hp.pull (b.trans c)).get k (fun x => j (t x)) hk (hi.pull c)
  apply (g.vadd m hs (g.smul m (g.mul he hf) hc)).cong
  intro y
  simp only [Elim.sweep,dif_pos (hlt y)]; rfl

theorem partialReduce (h : FieldOps A r) (hn : NatCan A n) (hh : Mat A r H)
    (hk : NatCan A k) (hle : ∀ x, k x ≤ m x) :
    Mat A r (fun x => Elim.reduce (H x) (k x)) := by
  apply Mat.iterate hn hn hk h.size (fun x => Elim.reduce (H x)) (h.identity hn)
  intro Y B u i a hi hs hlt
  have hl (y : Y) := (hlt y).trans_le (hle (u y))
  have hz := (h.pull a).scan (hn.pull a) ((hh.pull a).row (fun y => ⟨i y,hl y⟩) hi) hs
  apply hz.can.cong
  intro y; simp only [Elim.reduce,dif_pos (hl y)]

theorem solve (h : FieldOps A r) (hm : NatCan A m) (hn : NatCan A n)
    (hh : Mat A r H) (hy : Vector A r y) :
    Vector A r (fun x => Elim.solve (H x) (y x)) := by
  simp only [Elim.solve,build_apply]
  apply Vector.iterate hn hm h.size (fun x => partialSolve (H x) (y x)) (h.vzero hn)
  intro Y B u i b hi hs hlt
  let j (z : Y) : Fin (m (u z)) := ⟨i z,hlt z⟩
  have g := h.pull b
  have p := g.partialReduce (hn.pull b) (hh.pull b) hi (fun z => (hlt z).le)
  have z := g.sweep (hn.pull b) p ((hh.pull b).row j hi) ((hy.pull b).get j hi) hs
  apply z.cong
  intro x; simp only [partialSolve,dif_pos (hlt x)]; rfl

end FieldOps
end HardRank
#print axioms HardRank.FieldOps.solve
