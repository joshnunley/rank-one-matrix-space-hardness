import ObservedLabels
open Module TableCode
open scoped Classical
noncomputable section
namespace Shortening
variable {K V G U I J P N E : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup G] [Module K G] [AddCommGroup U] [Module K U] {d t : ℕ}

/-- Predicates factor through the measurement space G. Comparisons
are square linear maps, allowing rank deficiency. -/
structure Program (K V G I J P : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup G] [Module K G] where
  loc : J → Bool → I
  output : J → Bool → V →ₗ[K] V
  atNode : P → I
  test : P → V → Prop
  small : ∀ p, ∃ (u : V →ₗ[K] G) (Q : G → Prop), test p = fun x => Q (u x)

def Program.system (H : Program K V G I J P) : Checks I V J V where
  left j := H.loc j false
  right j := H.loc j true
  lhs j := H.output j false
  rhs j := H.output j true
  predicates i := {Q | ∃ p, H.atNode p = i ∧ H.test p = Q}

theorem Program.valid (H : Program K V G I J P) (x : I → V) :
    Consistent H.system x ↔ (∀ p, H.test p (x (H.atNode p))) ∧
      ∀ j, H.output j false (x (H.loc j false)) = H.output j true (x (H.loc j true)) := by
  constructor
  · exact fun h => ⟨fun p => h.1 _ _ ⟨p,rfl,rfl⟩,h.2⟩
  · rintro ⟨h,hj⟩
    refine ⟨?_,hj⟩
    rintro _ _ ⟨p,rfl,rfl⟩
    exact h p

/-- A node keeps its ordinary projection and a tag. Each directed
edge targets a node with zero tag and uses the tag at its source. -/
structure Network (K V G N E : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup G] [Module K G] where
  tag : N → V →ₗ[K] G
  guard : N → G → Prop
  src : E → N
  dst : E → N
  delta : E → G →ₗ[K] V
  zero : ∀ e, tag (dst e) = 0

namespace Network
variable (D : Network K V G N E) (O : Observation K V U d t)

def action (e : E) (x : V) := x + D.delta e (D.tag (D.src e) x)

def Valid (x : N → V) : Prop :=
  (∀ n, D.guard n (D.tag n (x n))) ∧ ∀ e, D.action e (x (D.src e)) = x (D.dst e)

def short (e : E) (i : K) : U × G →ₗ[K] U × G :=
  (LinearMap.fst K U G + (O.see i).comp ((D.delta e).comp (LinearMap.snd K U G))).prod 0

theorem intertwine (e : E) (i : K) (x : V) :
    D.short O e i (O.read (D.tag (D.src e)) i x) =
      O.read (D.tag (D.dst e)) i (D.action e x) := by
  rw [D.zero]
  exact Prod.ext (map_add (O.see i) _ _).symm rfl

abbrev Compare (K N E : Type) := (N × K × K) ⊕ (E × K)
abbrev Guard (K N : Type) := (N × K) × Bool

def split : Program K (U × G) G (N × K) (Compare K N E) (Guard K N) where
  loc j b := match j with
    | .inl (n,i,k) => (n,if b then k else i)
    | .inr (e,i) => (if b then D.dst e else D.src e,i)
  output j b := match j with
    | .inl (n,i,k) =>
      let c := overlap (O.read (D.tag n) i) (O.read (D.tag n) k)
      if b then c.right else c.left
    | .inr (e,i) => if b then LinearMap.id else D.short O e i
  atNode p := p.1
  test p := if p.2 then fun a => D.guard p.1.1 a.2 else
    fun a => a ∈ Set.range (O.pad (D.tag p.1.1) p.1.2)
  small := by
    rintro ⟨⟨n,i⟩,b⟩
    cases b
    · exact O.pad_small _ _
    · exact ⟨LinearMap.snd K U G,D.guard n,rfl⟩

def lift (x : N → V) (z : N × K) := O.read (D.tag z.1) z.2 (x z.1)

theorem extend (x : N → V) (h : D.Valid x) :
    Consistent (D.split O).system (D.lift O x) := by
  apply ((D.split O).valid _).mpr
  constructor
  · rintro ⟨⟨n,i⟩,b⟩
    cases b
    · exact ⟨_,O.pad_see (D.tag n) i (x n)⟩
    · exact h.1 n
  · rintro (⟨n,i,k⟩|⟨e,i⟩)
    · exact (overlap (O.read (D.tag n) i) (O.read (D.tag n) k)).agree (x n)
    · exact (D.intertwine O e i (x (D.src e))).trans
        (congrArg (O.read (D.tag (D.dst e)) i) (h.2 e))

end Network
end Shortening
#print axioms Shortening.Network.intertwine
#print axioms Shortening.Network.extend
