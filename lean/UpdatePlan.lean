import NetworkLayout
open Module TableCode
open scoped Classical
noncomputable section
namespace Shortening
variable {K V G I J P : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup G] [Module K G] {k : ℕ}

abbrev Node (I J P : Type) (k : ℕ) := (I ⊕ P) ⊕ (J × Bool × (Fin (k+1) ⊕ Fin k))
abbrev LinkId (J P : Type) (k : ℕ) := (P ⊕ J) ⊕ (J × Bool × Option (Fin k × Bool))

structure Plan (H : Program K V G I J P) (k : ℕ) where
  embed : K →ₗ[K] G
  take : G →ₗ[K] K
  cancel : ∀ a, take (embed a) = a
  tag : P → V →ₗ[K] G
  guard : P → G → Prop
  test : ∀ p, H.test p = fun x => guard p (tag p x)
  seq : J → Bool → ℕ → Update K V
  last : ∀ j b, Update.run (seq j b) LinearMap.id k = H.output j b

variable {H : Program K V G I J P}

theorem plan_exists [FiniteDimensional K V] (H : Program K V G I J P)
    (hk : finrank K V ≤ k) (s : K →ₗ[K] G) (r : G →ₗ[K] K) (hs : ∀ a, r (s a) = a) :
    Nonempty (Plan H k) := by
  choose u Q hu using H.small
  choose q hq using fun j b => Update.factor (H.output j b) k hk
  exact ⟨⟨s,r,hs,u,Q,hu,q,hq⟩⟩

namespace Plan
variable (Z : Plan H k)

def base (i : I) : Node I J P k := .inl (.inl i)
def gate (p : P) : Node I J P k := .inl (.inr p)
def state (j : J) (b : Bool) (i : Fin (k+1)) : Node I J P k := .inr (j,b,.inl i)
def aug (j : J) (b : Bool) (i : Fin k) : Node I J P k := .inr (j,b,.inr i)

def net : Network K V G (Node I J P k) (LinkId J P k) where
  tag n := match n with
    | .inl (.inr p) => Z.tag p
    | .inr (j,b,.inr i) => Z.embed.comp (Z.seq j b i).form
    | _ => 0
  guard n := match n with
    | .inl (.inr p) => Z.guard p
    | _ => fun _ => True
  src e := match e with
    | .inl (.inl p) => gate p
    | .inl (.inr j) => state j false (Fin.last k)
    | .inr (j,b,none) => base (H.loc j b)
    | .inr (j,b,some (i,_)) => aug j b i
  dst e := match e with
    | .inl (.inl p) => base (H.atNode p)
    | .inl (.inr j) => state j true (Fin.last k)
    | .inr (j,b,none) => state j b 0
    | .inr (j,b,some (i,c)) => state j b (if c then i.succ else i.castSucc)
  delta e := match e with
    | .inr (j,b,some (i,true)) => Z.take.smulRight (Z.seq j b i).add
    | _ => 0
  zero := by
    rintro ((p|j)|⟨j,b,_|⟨i,c⟩⟩) <;> rfl

theorem zero_action {e : LinkId J P k} (h : Z.net.delta e = 0) :
    Z.net.action e = id := by
  funext x
  simp [Network.action,h]

theorem act_step (j : J) (b : Bool) (i : Fin k) :
    Z.net.action (.inr (j,b,some (i,true))) = (Z.seq j b i).act := by
  funext x
  change x + Z.take (Z.embed ((Z.seq j b i).form x)) • (Z.seq j b i).add = _
  rw [Z.cancel]
  rfl

def eval (x : I → V) : Node I J P k → V
  | .inl (.inl i) => x i
  | .inl (.inr p) => x (H.atNode p)
  | .inr (j,b,.inl i) => Update.run (Z.seq j b) LinearMap.id i (x (H.loc j b))
  | .inr (j,b,.inr i) => Update.run (Z.seq j b) LinearMap.id i (x (H.loc j b))

theorem forward (x : I → V) (hx : Consistent H.system x) : Z.net.Valid (Z.eval x) := by
  obtain ⟨hp,hc⟩ := (H.valid x).mp hx
  constructor
  · rintro ((i|p)|⟨j,b,i|i⟩)
    · trivial
    · have h := hp p
      rw [Z.test] at h
      exact h
    · trivial
    · trivial
  · rintro ((p|j)|⟨j,b,_|⟨i,c⟩⟩)
    · rw [Z.zero_action rfl]; rfl
    · rw [Z.zero_action rfl]
      change Update.run (Z.seq j false) LinearMap.id k (x (H.loc j false)) =
        Update.run (Z.seq j true) LinearMap.id k (x (H.loc j true))
      rw [Z.last,Z.last,hc]
    · rw [Z.zero_action rfl]; rfl
    · cases c
      · rw [Z.zero_action rfl]; rfl
      · rw [Z.act_step]; rfl

end Plan
end Shortening
#print axioms Shortening.plan_exists
#print axioms Shortening.Plan.forward
