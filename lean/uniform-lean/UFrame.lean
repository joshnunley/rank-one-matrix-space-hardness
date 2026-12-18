import UAdvance

/- A field change by running sums with a specified, total decoding on
   every target-field symbol. The input and output coordinates and the
   predicate indices are explicit. -/
namespace HardRank
open Shortening Transport TableCode CrossField
open scoped Classical
noncomputable section

structure Frame (T Q : Type) [Field T] [Field Q] where
  I : Type
  J : Type
  Z : Type
  P : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [fz : Fintype Z]
  [fp : Fintype P]
  [ni : Nonempty I]
  sites : Numbering I
  edges : Numbering J
  views : Numbering Z
  tests : Numbering P
  default : Z
  n : ℕ
  m : ℕ
  up : T ↪ Q
  down : Q → T
  cancel : Function.LeftInverse down up
  loc : J → Bool → I
  which : J → Bool → Z
  weight : I → (Z × Fin m ⊕ P × Fin 4) → Fin n → T
  accept : I → P → Tag T → Prop

attribute [instance] Frame.fi Frame.fj Frame.fz Frame.fp Frame.ni

namespace Frame
variable {T Q : Type} [Field T] [Field Q] (W : Frame T Q)

abbrev Rows := W.Z × Fin W.m ⊕ W.P × Fin 4
abbrev Slots := Reg W.n W.Rows
abbrev Rules := Gate W.n W.Rows ⊕ W.P
abbrev Values := W.Slots → Q

def rows : Numbering W.Rows :=
  (W.views.prod (Numbering.fin W.m)).sum (W.tests.prod (Numbering.fin 4))

def cells : Numbering W.Slots :=
  (Numbering.fin W.n).sum (W.rows.prod (Numbering.fin (W.n+1)))

def rules : Numbering W.Rules :=
  ((Numbering.fin W.n).sum (W.rows.sum (W.rows.prod (Numbering.fin W.n)))).sum W.tests

theorem cells_card : W.cells.card = slots W.views.card W.m W.tests.card W.n := rfl

theorem rules_card : W.rules.card = W.cells.card + W.tests.card := by
  change W.n+(W.rows.card+W.rows.card*W.n)+W.tests.card =
    W.n+W.rows.card*(W.n+1)+W.tests.card
  ring

def send (z : W.Z) : W.Values →ₗ[Q] W.Values :=
  LinearMap.pi fun r => match r with
  | .inr (.inl (_,k),_) => LinearMap.proj (.inr (.inl (z,k),Fin.last W.n))
  | _ => 0

def tag : W.Rules → W.Values →ₗ[Q] Tag Q
  | .inl (.inl i) => LinearMap.pi fun _ => LinearMap.proj (.inl i)
  | .inl (.inr (.inl r)) => LinearMap.pi fun _ => LinearMap.proj (.inr (r,0))
  | .inl (.inr (.inr (r,i))) => LinearMap.pi
      ![LinearMap.proj (.inr (r,i.succ)),LinearMap.proj (.inr (r,i.castSucc)),
        LinearMap.proj (.inl i),0]
  | .inr p => LinearMap.pi fun k => LinearMap.proj (.inr (.inr (p,k),Fin.last W.n))

def guard (s : W.I) : W.Rules → Tag Q → Prop
  | .inl (.inl _) => fun z => W.up (W.down (z 0)) = z 0
  | .inl (.inr (.inl _)) => fun z => z 0 = W.up 0
  | .inl (.inr (.inr (r,i))) => fun z =>
    z 0 = W.up (W.down (z 1) + W.down (z 2) * W.weight s r i)
  | .inr p => fun z => W.accept s p (W.down ∘ z)

def valid (s : W.I) (p : W.Rules) (y : W.Values) := W.guard s p (W.tag p y)

def program : Program Q W.Values (Tag Q) W.I W.J (W.I × W.Rules) where
  loc := W.loc
  output j b := W.send (W.which j b)
  atNode p := p.1
  test p := W.valid p.1 p.2
  small := fun p => ⟨W.tag p.2,W.guard p.1 p.2,rfl⟩

theorem bounded : Bounded W.program.system (W.cells.card + W.tests.card) := by
  intro s
  refine ⟨Finset.univ.image (W.valid s),Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_univ,← W.rules_card,W.rules.card_eq]
  intro f
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(s,p),rfl,rfl⟩
  · rintro ⟨⟨s,p⟩,rfl,rfl⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩

def deck [Fintype Q] : Deck Q where
  S := {
    I := W.I, J := W.J, P := W.I × W.Rules, V := W.Values
    fi := inferInstance, fj := inferInstance, fp := inferInstance, fv := inferInstance
    ni := inferInstance, code := W.program }
  sites := W.sites
  edges := W.edges
  gates := W.sites.prod W.rules
  d := W.cells.card
  coord := LinearEquiv.funCongrLeft Q Q W.cells.ix.symm
  tag := fun p => W.tag p.2
  guard := fun p => W.guard p.1 p.2
  exactTest := fun _ => rfl

theorem count [Fintype Q] : W.deck.S.count = W.sites.card + W.edges.card +
    W.sites.card * (W.cells.card + W.tests.card) := by
  rw [← W.deck.counts,← W.rules_card]; rfl

end Frame
end
end HardRank

#print axioms HardRank.Frame.bounded
#print axioms HardRank.Frame.count
