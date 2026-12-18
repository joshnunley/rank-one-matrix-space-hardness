import UField

noncomputable section
namespace HardRank
variable {X : Type} {A : View X} {F : Type} {e : Numbering F} {v w : X → F}

theorem Elem.const (A : View X) (e : Numbering F) (c : F) :
    Elem A (fun _ => e) (fun _ => c) := A.lit _

/-- Hardwire a constant table of answers to a fixed finite set of queries. -/
theorem Elem.lookup (h : Elem A (fun _ => e) v) (f : F → V) :
    Can A (fun x => f (v x)) := by
  let g (i : Fin e.card) := f (e.ix.symm i)
  have hs := Can.tab_get (e:=fun _ => g) (A.constant (V.tab g)) (fun x => e.ix (v x)) h.idx
  exact hs.cong fun x => by simp [g]

theorem Elem.unary (h : Elem A (fun _ => e) v) (f : F → F) :
    Elem A (fun _ => e) (fun x => f (v x)) := h.lookup (fun a => e.rep (f a))

theorem Elem.binary (h : Elem A (fun _ => e) v) (k : Elem A (fun _ => e) w) (f : F → F → F) :
    Elem A (fun _ => e) (fun x => f (v x) (w x)) := by
  let g (a : F) (i : Fin e.card) := f a (e.ix.symm i)
  have hs : Vector A (fun _ => e) (fun x => g (v x)) := h.lookup (fun a => e.vec (g a))
  exact (hs.get (fun x => e.ix (w x)) k.idx).cong fun x => by simp [g]

theorem FieldOps.fixed [Field F] (A : View X) (e : Numbering F) :
    FieldOps A (fun _ => e) where
  size := A.lit e.card
  zero := Elem.const A e 0
  one := Elem.const A e 1
  plus _ h k := h.binary k (· + ·)
  times _ h k := h.binary k (· * ·)
  minus _ h := h.unary (-·)
  inverse _ h := h.unary (·⁻¹)

variable {K : X → Type} [∀ x, Field (K x)] {r : (x : X) → Numbering (K x)}
    {n : X → ℕ}

/-- A field state uses at most one field label. -/
theorem FieldOps.iterate (h : FieldOps A r) (hn : NatCan A n)
    (st : (x : X) → ℕ → K x) (hz : Elem A r fun x => st x 0)
    (step : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : Y → Nat},
      Access A B u → NatCan B i → Elem B (fun y => r (u y)) (fun y => st (u y) (i y)) →
      (∀ y, i y < n (u y)) → Elem B (fun y => r (u y)) (fun y => st (u y) (i y + 1))) :
    Elem A r (fun x => st x (n x)) :=
  hn.iterate (fun x i => (r x).num (st x i)) hz.idx h.size.size
    (fun x i _ => ((r x).ix (st x i)).isLt.le) step

theorem FieldOps.sum (h : FieldOps A r) (hn : NatCan A n)
    (f : (x : X) → Fin (n x) → K x)
    (he : ∀ {Y : Type} {B : View Y} {u : Y → X} (i : (y : Y) → Fin (n (u y))),
      Access A B u → NatCan B (fun y => (i y).val) →
        Elem B (fun y => r (u y)) (fun y => f (u y) (i y))) :
    Elem A r (fun x => ∑ i, f x i) := by
  let g (x : X) (i : ℕ) := if h : i < n x then f x ⟨i,h⟩ else 0
  let st (x : X) (i : ℕ) := ∑ j ∈ Finset.range i, g x j
  have hz : Elem A r (fun x => st x 0) := h.zero.cong fun x => by simp [st]
  have hf : Elem A r (fun x => st x (n x)) := by
    apply h.iterate hn st hz
    intro Y B u i a hi hs hi'
    apply ((h.pull a).add hs (he (fun y => ⟨i y,hi' y⟩) a hi)).cong
    intro y
    simp [st,Finset.sum_range_succ,g,hi' y]
  apply hf.cong
  intro x
  rw [show st x (n x) = _ from (Fin.sum_univ_eq_sum_range (g x) (n x)).symm]
  simp [g]

theorem FieldOps.pow (h : FieldOps A r) (hn : NatCan A n)
    {v : (x : X) → K x} (hv : Elem A r v) : Elem A r (fun x => (v x)^(n x)) := by
  apply h.iterate hn (fun x i => v x ^ i) (h.one.cong fun x => (pow_zero _).symm)
  intro Y B u i a _ hs _
  exact ((h.pull a).mul hs (hv.pull a)).cong fun _ => (pow_succ _ _).symm

end HardRank
#print axioms HardRank.FieldOps.fixed
#print axioms HardRank.FieldOps.sum
