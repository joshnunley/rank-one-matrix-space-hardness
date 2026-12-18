import UFrame

namespace HardRank
open Shortening Transport TableCode CrossField
open scoped Classical
noncomputable section
namespace Frame
variable {T Q : Type} [Field T] [Field Q] (W : Frame T Q)

open Finset

def total (s : W.I) (v : Arr T W.n) (r : W.Rows) :=
  ∑ j, W.weight s r j * v j

def sum (s : W.I) (v : Arr T W.n) (r : W.Rows) (k : Fin (W.n+1)) :=
  ∑ j ∈ range k.val, if h : j < W.n then W.weight s r ⟨j,h⟩ * v ⟨j,h⟩ else 0

theorem zero (s : W.I) (v : Arr T W.n) (r : W.Rows) : W.sum s v r 0 = 0 := by simp [sum]

theorem succ (s : W.I) (v : Arr T W.n) (r : W.Rows) (j : Fin W.n) :
    W.sum s v r j.succ = W.sum s v r j.castSucc + v j * W.weight s r j := by
  simp [sum,sum_range_succ,j.isLt,mul_comm]

theorem finish (s : W.I) (v : Arr T W.n) (r : W.Rows) :
    W.sum s v r (Fin.last W.n) = W.total s v r :=
  (sum_fin_eq_sum_range (fun i => W.weight s r i * v i)).symm

def encode (s : W.I) : Arr T W.n ↪ W.Values where
  toFun v := Sum.elim (fun i => W.up (v i)) (fun p => W.up (W.sum s v p.1 p.2))
  inj' := by
    intro x y e
    exact funext fun j => W.up.injective (congrFun e (.inl j))

theorem recover (s : W.I) (y : W.Values) :
    (∀ g, W.valid s (.inl g) y) ↔ ∃ v, W.encode s v = y := by
  constructor
  · intro h
    let v : Arr T W.n := fun i => W.down (y (.inl i))
    refine ⟨v,?_⟩
    funext r
    rcases r with i|⟨r,k⟩
    · exact h (.inl i)
    change W.up (W.sum s v r k) = y (.inr (r,k))
    induction k using Fin.induction with
    | zero => rw [zero]; exact (h (.inr (.inl r))).symm
    | succ i ih =>
      have ht : y (.inr (r,i.succ)) = W.up (W.down (y (.inr (r,i.castSucc))) +
          W.down (y (.inl i)) * W.weight s r i) := h (.inr (.inr (r,i)))
      rw [succ,ht,← ih,W.cancel]
  · rintro ⟨v,rfl⟩ (i|r|⟨r,i⟩)
    · exact congrArg W.up (W.cancel (v i))
    · exact congrArg W.up (W.zero s v r)
    · change W.up (W.sum s v r i.succ) = W.up
        (W.down (W.up (W.sum s v r i.castSucc)) + W.down (W.up (v i)) * W.weight s r i)
      rw [succ,W.cancel,W.cancel]

def passes (s : W.I) (v : Arr T W.n) := ∀ p, W.accept s p (fun k => W.total s v (.inr (p,k)))

theorem endTest (s : W.I) (v : Arr T W.n) (p : W.P) :
    W.valid s (.inr p) (W.encode s v) ↔ W.accept s p (fun k => W.total s v (.inr (p,k))) := by
  change W.accept s p (fun k => W.down (W.up (W.sum s v (.inr (p,k)) (Fin.last W.n)))) ↔ _
  have hc (v : T) := W.cancel v
  simp only [finish,hc]

theorem allowed (s : W.I) (y : W.Values) :
    W.program.system.allowed s y ↔ ∃ v, W.passes s v ∧ W.encode s v = y := by
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := (W.recover s y).mp fun g => h _ ⟨(s,.inl g),rfl,rfl⟩
    exact ⟨v,fun p => (W.endTest s v p).mp (h _ ⟨(s,.inr p),rfl,rfl⟩),rfl⟩
  rintro ⟨v,hv,rfl⟩ _ ⟨⟨s,g|p⟩,rfl,rfl⟩
  · exact (W.recover s _).mpr ⟨v,rfl⟩ g
  · exact (W.endTest s v p).mpr (hv p)

def exportRow : Arr T W.m ↪ W.Values where
  toFun v r := match r with
    | .inr (.inl (_,k),_) => W.up (v k)
    | _ => 0
  inj' := by
    intro v w h
    exact funext fun k => W.up.injective (congrFun h (.inr (.inl (W.default,k),0)))

theorem sends (s : W.I) (v : Arr T W.n) (z : W.Z) :
    W.send z (W.encode s v) = W.exportRow (fun k => W.total s v (.inl (z,k))) := by
  funext r
  rcases r with i|⟨⟨_,k⟩|p,u⟩
  · rfl
  · exact congrArg W.up (W.finish s v (.inl (z,k)))
  · rfl

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module T M] [Module T N]

def transfer (H : Checks W.I M W.J N)
    (a : M ≃ₗ[T] Arr T W.n) (b : N ≃ₗ[T] Arr T W.m)
    (hl : (fun j => W.loc j false) = H.left) (hr : (fun j => W.loc j true) = H.right)
    (ha : ∀ s x, W.passes s (a x) ↔ H.allowed s x)
    (h₀ : ∀ j x k, W.total (H.left j) (a x) (.inl (W.which j false,k)) = b (H.lhs j x) k)
    (h₁ : ∀ j x k, W.total (H.right j) (a x) (.inl (W.which j true,k)) = b (H.rhs j x) k) :
    AtSite H W.program.system where
  input s := a.toEquiv.toEmbedding.trans (W.encode s)
  output := b.toEquiv.toEmbedding.trans W.exportRow
  left := hl
  right := hr
  allowed := by
    intro s y
    rw [W.allowed]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨x,rfl⟩ := a.surjective v
      exact ⟨x,(ha s x).mp hv,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨a x,(ha s x).mpr hx,rfl⟩
  lhs j x _ := (W.sends _ (a x) _).trans (congrArg W.exportRow (funext (h₀ j x)))
  rhs j x _ := (W.sends _ (a x) _).trans (congrArg W.exportRow (funext (h₁ j x)))

end Frame
end
end HardRank

#print axioms HardRank.Frame.transfer
