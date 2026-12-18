import Network
open Module TableCode
open scoped Classical
noncomputable section
namespace Transport
open Shortening

structure Replacement {I A J B U V W D : Type} (C : Checks I A J B) (H : Checks U V W D)
    (len cap : ℕ) (μ : ℝ) : Prop where
  wired : Wired C H len cap μ
  extend : ∀ x, Consistent H x → ∃ y, Consistent C y

theorem through_rounds {Is As Js Bs : ℕ → Type}
    (H : ∀ j, Checks (Is j) (As j) (Js j) (Bs j))
    {r len cap : ℕ} {μ : ℝ} (hw : ∀ j < r, Replacement (H j) (H (j+1)) len cap μ)
    (h : ∃ x, Consistent (H r) x) : ∃ y, Consistent (H 0) y := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨x,hx⟩ := h
    exact ih (fun j hj => hw j (by omega)) ((hw r (by omega)).extend x hx)

end Transport
#print axioms Transport.through_rounds

namespace Shortening
variable {K V G U I J P N E : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup G] [Module K G] [AddCommGroup U] [Module K U] {d t len cap : ℕ} {μ : ℝ}

namespace Network
variable (D : Network K V G N E) (O : Observation K V U d t)

def block (n : N) : Block K V G d t (D.split O).system where
  R := O.family (D.tag n)
  index i := (n,i)
  pad := O.pad (D.tag n)
  valid := fun i => ⟨((n,i),false),rfl,rfl⟩
  compare := by
    intro i j _
    let c := overlap (O.read (D.tag n) i) (O.read (D.tag n) j)
    exact ⟨c.decode ∘ c.left,c.decode ∘ c.right,⟨.inl (n,i,j),rfl,rfl,c.decode,rfl,rfl⟩,
      O.comparison (D.tag n) i j⟩

theorem view (n : N) (i : K) (x : V) :
    (D.block O n).view i x = O.read (D.tag n) i x := O.pad_see _ _ _

theorem test (n : N) : Tests (D.block O n) (fun x => D.guard n (D.tag n x)) := by
  intro i
  refine ⟨fun a => D.guard n a.2,⟨((n,i),true),rfl,rfl⟩,fun x => ?_⟩
  rw [D.view]
  rfl

theorem send (e : E) : Sends (D.block O (D.src e)) (D.block O (D.dst e)) (D.action e) := by
  intro i
  refine ⟨D.short O e i,id,⟨.inr (e,i),rfl,rfl,id,rfl,rfl⟩,?_,rfl⟩
  funext x
  rw [Function.comp_apply,Function.comp_apply,D.view,D.view,D.intertwine]

/-- Paths use an edge backwards only for an identity comparison. -/
inductive Trace (s : N) : N → (V → V) → ℕ → Prop
  | start : Trace s s id 0
  | next {f k} (e : E) : Trace s (D.src e) f k →
      Trace s (D.dst e) (D.action e ∘ f) (k+1)
  | back {f k} (e : E) : D.action e = id → Trace s (D.dst e) f k →
      Trace s (D.src e) f (k+1)

theorem path {s z : N} {f : V → V} {k : ℕ} (h : D.Trace s z f k) :
    Route (D.block O s) (D.block O z) f k := by
  induction h with
  | start => exact .start
  | next e _ ih => exact .next ih (D.send O e)
  | back e he _ ih =>
    have h := D.send O e
    rw [he] at h
    exact .back ih h

structure Blueprint (D : Network K V G N E) (H : Program K V G I J P) (len : ℕ) where
  base : I → N
  cover : ∀ z, ∃ i f k, k ≤ len ∧ D.Trace (base i) z f k
  check : ∀ p, ∃ z k, k ≤ len ∧ D.Trace (base (H.atNode p)) z id k ∧
    (fun x => D.guard z (D.tag z x)) = H.test p
  meet : ∀ j, ∃ z, ∀ b, ∃ k, k ≤ len ∧
    D.Trace (base (H.loc j b)) z (H.output j b) k
  forward : ∀ x, Consistent H.system x → ∃ y, D.Valid y

variable {D} {H : Program K V G I J P}
variable (B : D.Blueprint H len)

def Blueprint.layout : Layout K G d t len (D.split O).system H.system where
  base i := D.block O (B.base i)
  covers := by
    rintro ⟨z,i⟩
    obtain ⟨u,f,k,hk,ht⟩ := B.cover z
    exact ⟨u,_,f,k,i,hk,D.path O ht,rfl⟩
  guards := by
    rintro _ _ ⟨p,rfl,rfl⟩
    obtain ⟨z,k,hk,ht,hg⟩ := B.check p
    exact ⟨_,k,hk,D.path O ht,hg ▸ D.test O z⟩
  comparisons := by
    intro j
    obtain ⟨z,hz⟩ := B.meet j
    obtain ⟨u,hu,hl⟩ := hz false
    obtain ⟨v,hv,hr⟩ := hz true
    exact ⟨_,_,_,u,v,id,hu,hv,D.path O hl,D.path O hr,rfl,rfl⟩

theorem Blueprint.replace [Fintype K] {p : ℕ} [CharP K p]
    (B : D.Blueprint H len) (hr : Room K p d t cap μ) :
    Transport.Replacement (D.split O).system H.system len cap μ := by
  refine ⟨⟨K,G,inferInstance,inferInstance,inferInstance,inferInstance,p,d,t,inferInstance,hr,⟨B.layout O⟩⟩,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := B.forward x hx
  exact ⟨D.lift O y,D.extend O y hy⟩

end Network
end Shortening
#print axioms Shortening.Network.Blueprint.layout
#print axioms Shortening.Network.Blueprint.replace
