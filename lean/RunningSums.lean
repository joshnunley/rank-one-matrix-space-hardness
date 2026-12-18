import SiteRecode
open Module Finset TableCode Shortening Transport
open scoped Classical
noncomputable section
namespace CrossField
variable {T Q A R : Type} [Field T] [Field Q] [AddCommGroup A] [Module T A] {n : ℕ}

abbrev Reg (n : ℕ) (R : Type) := Fin n ⊕ R × Fin (n+1)
abbrev Gate (n : ℕ) (R : Type) := Fin n ⊕ R ⊕ R × Fin n

variable (e : T ↪ Q) (B : Basis (Fin n) T A) (f : R → A →ₗ[T] T)

def run (a : A) (r : R) (k : Fin (n+1)) : T :=
  ∑ j ∈ range k.val, if h : j < n then B.repr a ⟨j,h⟩ * f r (B ⟨j,h⟩) else 0

theorem first (a : A) (r : R) : run B f a r 0 = 0 := by simp [run]
theorem next (a : A) (r : R) (i : Fin n) :
    run B f a r i.succ = run B f a r i.castSucc + B.repr a i * f r (B i) := by
  simp [run,sum_range_succ,i.isLt]
theorem last (a : A) (r : R) : run B f a r (Fin.last n) = f r a := by
  calc
    _ = ∑ i, B.repr a i * f r (B i) := (sum_fin_eq_sum_range _).symm
    _ = f r (∑ i, B.repr a i • B i) := by simp only [map_sum,map_smul,smul_eq_mul]
    _ = _ := by rw [B.sum_repr]

def write : A ↪ (Reg n R → Q) where
  toFun a := Sum.elim (fun i => e (B.repr a i)) (fun p => e (run B f a p.1 p.2))
  inj' := by
    intro a b h
    apply B.repr.injective
    ext i
    exact e.injective (congrFun h (.inl i))

def test : Gate n R → (Reg n R → Q) → Prop
  | .inl i => fun y => y (.inl i) ∈ Set.range e
  | .inr (.inl r) => fun y => y (.inr (r,0)) = e 0
  | .inr (.inr (r,i)) => fun y => y (.inr (r,i.succ)) =
      e (Function.invFun e (y (.inr (r,i.castSucc))) + Function.invFun e (y (.inl i)) * f r (B i))

theorem small (p : Gate n R) : SmallTest Q (test e B f p) := by
  rcases p with i|r|⟨r,i⟩
  · exact ⟨LinearMap.pi fun _ => LinearMap.proj (.inl i),fun v => v 0 ∈ Set.range e,rfl⟩
  · exact ⟨LinearMap.pi fun _ => LinearMap.proj (.inr (r,0)),fun v => v 0 = e 0,rfl⟩
  exact ⟨LinearMap.pi ![LinearMap.proj (.inr (r,i.succ)),LinearMap.proj (.inr (r,i.castSucc)),
    LinearMap.proj (.inl i),0],fun v =>
    v 0 = e (Function.invFun e (v 1) + Function.invFun e (v 2) * f r (B i)),rfl⟩

omit [Field Q] in
theorem exact_run (y : Reg n R → Q) :
    (∀ p, test e B f p y) ↔ ∃ a, write e B f a = y := by
  have he := Function.leftInverse_invFun e.injective
  constructor
  · intro h
    let a := B.equivFun.symm fun i => Function.invFun e (y (.inl i))
    have ha (i : Fin n) : y (.inl i) = e (B.repr a i) := by
      have hh := congrFun (B.equivFun.apply_symm_apply (fun i => Function.invFun e (y (.inl i)))) i
      change B.repr a i = _ at hh
      rw [hh]
      obtain ⟨t,ht⟩ : y (.inl i) ∈ Set.range e := h (.inl i)
      rw [← ht,he]
    refine ⟨a,?_⟩
    funext p
    rcases p with i|⟨r,k⟩
    · exact (ha i).symm
    change e (run B f a r k) = _
    induction k using Fin.induction with
    | zero =>
      rw [first]
      exact (h (.inr (.inl r))).symm
    | succ i ih =>
      have hs := h (.inr (.inr (r,i)))
      simp only [test] at hs
      rw [next,hs]
      rw [← ih,ha,he,he]
  · rintro ⟨a,rfl⟩ (i|r|⟨r,i⟩)
    · exact ⟨_,rfl⟩
    · exact congrArg e (first B f a r)
    change e (run B f a r i.succ) = e (Function.invFun e (e (run B f a r i.castSucc)) +
      Function.invFun e (e (B.repr a i)) * f r (B i))
    rw [he,he,next]

end CrossField
#print axioms CrossField.exact_run
#print axioms CrossField.small
