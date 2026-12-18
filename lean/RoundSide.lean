import BitProjection
open Finset Matrix AxisFit DistanceRank
open scoped Classical
noncomputable section
namespace Outer.Routing
variable {F : Type} [Field F] {n m s : ℕ}

def repeatMatrix (F : Type) [Field F] (π : Fin m → Fin n) :
    Square F n →ₗ[F] Square F m where
  toFun M := M.submatrix π π
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {π : Fin m → Fin n} {σ : Fin n → Fin m}

theorem repeat_rank (h : Function.RightInverse σ π) (M : Square F n) :
    (repeatMatrix F π M).rank = M.rank := by
  have he : (M.submatrix π π).submatrix σ σ = M := by
    ext i j
    exact congrArg₂ (fun x y => M x y) (h i) (h j)
  refine le_antisymm (rank_part M π π) ?_
  exact (congrArg Matrix.rank he.symm).le.trans (rank_part _ σ σ)

theorem repeat_columns (h : Function.RightInverse σ π)
    (L : Submodule F (Square F n)) (P : Fin n → Prop) :
    columns (L.map (repeatMatrix F π)) (P ∘ π) = (columns L P).map (repeatMatrix F π) := by
  ext M
  constructor
  · rintro ⟨⟨X,hX,rfl⟩,hx⟩
    refine ⟨X,⟨hX,?_⟩,rfl⟩
    intro j hj i
    have he := hx (σ j) (by simpa only [Function.comp_apply,h j]) (σ i)
    change X (π (σ i)) (π (σ j)) = 0 at he
    rwa [h i,h j] at he
  rintro ⟨X,⟨hX,hx⟩,rfl⟩
  exact ⟨⟨X,hX,rfl⟩,fun j hj i => hx (π j) hj (π i)⟩

theorem repeat_solve {D : Fin n → Flag (Fin s)} {ε δ : ℝ} (h : Function.RightInverse σ π)
    (hs : Solves D δ) (he : (m:ℝ)^(1-ε) ≤ (n:ℝ)^(1-δ)) :
    Solves (D ∘ π) ε := by
  intro F f hf
  obtain ⟨L,hL⟩ := hs F
  refine ⟨L.map (repeatMatrix F π),?_⟩
  intro C
  let P := fun j => Flag.live C (D j)
  change Separates (columns _ (P ∘ π)) _ _
  rw [repeat_columns h]
  constructor
  · intro hc
    obtain ⟨X,hx,hr⟩ := (hL C).1 hc
    exact ⟨_,⟨X,hx,rfl⟩,(repeat_rank h X).trans hr⟩
  rintro hc _ ⟨X,hx,rfl⟩ hn
  rw [repeat_rank h]
  exact he.trans_lt ((hL C).2 hc X hx (fun h0 => hn (h0.symm ▸ map_zero _)))

theorem repeat_indices (hn : 0 < n) (hm : n ≤ m) :
    ∃ π : Fin m → Fin n, ∃ σ, Function.RightInverse σ π := by
  let π : Fin m → Fin n := fun i => ⟨i.val % n,Nat.mod_lt _ hn⟩
  exact ⟨π,Fin.castLE hm,fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

theorem round_power (hn : 1 < n) :
    n ≤ 2^(Nat.clog 2 n) ∧ 2^(Nat.clog 2 n) ≤ 2*n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  have hk := Nat.clog_pos (by decide : 1 < 2) hn
  have hs : 2^(Nat.clog 2 n-1) < n := Nat.lt_of_not_ge fun he =>
    (show Nat.clog 2 n-1 < Nat.clog 2 n by omega).not_ge
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 he)
  refine ⟨h,?_⟩
  calc
    _ = 2 * 2^(Nat.clog 2 n-1) := by rw [← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ _ := Nat.mul_le_mul_left _ hs.le

end Outer.Routing
#print axioms Outer.Routing.repeat_solve
#print axioms Outer.Routing.round_power
