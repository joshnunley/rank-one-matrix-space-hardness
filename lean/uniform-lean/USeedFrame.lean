import UAddress
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section

variable {T Q I : Type} [Field T] [Field Q] [Fintype T] [Fintype I]
    {b h : ℕ} (E : Address T I b) (C : ClauseSet I)
    (r : Numbering T) (e : T ↪ Q) (g : Q → T) (eg : Function.LeftInverse g e)

def views (r : Numbering T) : Numbering (Outer.View T) := (Numbering.bool.prod r).opt

def which (l : EdgeId T (3*b)) (c : Bool) : Outer.View T :=
  if c then none else some (decide (l.1.2 ≤ l.1.1),coord (3*b) l.1.2 l.2)

omit [Fintype T] in
theorem fetch_eq (h : ℕ) (l : EdgeId T (3*b)) (c : Bool) :
    fetch b h (which l c) = project b h l c := by cases c <;> rfl

abbrev FormId (T : Type) (b h : ℕ) :=
  Outer.View T × Fin (imageWidth b h) ⊕ Check T b h × Fin 4

def form (h : ℕ) (s : Site T (3*b)) : FormId T b h → Outer.Array T b h →ₗ[T] T
  | .inl (z,k) => (LinearMap.proj k).comp ((image T b h).toLinearMap.comp (fetch b h z))
  | .inr (p,k) => (LinearMap.proj k).comp (measure E h s p)

def frame (h : ℕ) : Frame T Q where
  I := Site T (3*b)
  J := EdgeId T (3*b)
  Z := Outer.View T
  P := Check T b h
  sites := sites r (3*b)
  edges := edges r (3*b)
  views := views r
  tests := checks r b h
  default := none
  n := Outer.size b h
  m := imageWidth b h
  up := e
  down := g
  cancel := eg
  loc := Outer.loc
  which := which
  weight s l j := form E h s l (unit T b h j)
  accept := accept E C h

theorem sum_eq (s : Site T (3*b)) (a : Outer.Array T b h) (l : FormId T b h) :
    (frame E C r e g eg h).total s (data T b h a) l = form E h s l a :=
  apply_sum _ _

theorem delivered (l : EdgeId T (3*b)) (c : Bool) (a : Outer.Array T b h)
    (k : Fin (imageWidth b h)) :
    (frame E C r e g eg h).total (loc l c) (data T b h a) (.inl (which l c,k)) =
      image T b h (project b h l c a) k := by
  rw [← fetch_eq]
  exact sum_eq E C r e g eg (loc l c) a (.inl (which l c,k))

theorem correct (hh : 0 < h) (hi : degree b + 1 ≤ Fintype.card T)
    (hp : 4*digitsWidth b h < Fintype.card T) (s : Site T (3*b)) (a : Outer.Array T b h) :
    (frame E C r e g eg h).passes s (data T b h a) ↔ (E.system C h hp).checks.allowed s a := by
  rw [← exact_tests E C hh hi hp]
  apply forall_congr'
  intro p
  have he : (fun k : Fin 4 => (frame E C r e g eg h).total s (data T b h a) (.inr (p,k))) =
      measure E h s p a := funext fun k => sum_eq E C r e g eg s a (.inr (p,k))
  change accept E C h s p _ ↔ _
  rw [he]

def transfer [Fintype Q] (hh : 0 < h) (hi : degree b+1 ≤ Fintype.card T)
    (hp : 4*digitsWidth b h < Fintype.card T) :
    AtSite (E.system C h hp).checks (frame E C r e g eg h).deck.S.checks :=
  (frame E C r e g eg h).transfer (E.system C h hp).checks
    (data T b h) (image T b h) rfl rfl (correct E C r e g eg hh hi hp)
    (fun j => delivered E C r e g eg j false) (fun j => delivered E C r e g eg j true)

end
end HardRank.Start

#print axioms HardRank.Start.transfer
