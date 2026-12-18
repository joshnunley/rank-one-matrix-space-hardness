import DyadicBasis

/- Independent statement check. No repository definition occurs in the proposition. -/
theorem Outer.explicit_promise {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ m : ℕ, 0 < m ∧ s ≤ m ∧ 3*m ≤ (K+s)^d ∧
    ∀ (F : Type) [Field F] [Finite F],
      ∃ G : ((Fin s × Fin s × Fin s × Bool × Bool × Bool) → Bool) →
        Fin m × Fin m → Matrix (Fin (3*m)) (Fin (3*m)) F,
      (∀ j, (∀ X Y i, G X (i,j) = G Y (i,j)) ∨
        ∃ a, ∀ X Y, X a = Y a → ∀ i, G X (i,j) = G Y (i,j)) ∧
      ∀ X, LinearIndependent F (G X) ∧
        let L := Submodule.span F (Set.range (G X))
        let sat := ∃ x : Fin s → Bool, ∀ i j k a b c,
          X (i,j,k,a,b,c) = true → x i = a ∨ x j = b ∨ x k = c
        (∃ Y ∈ L, Y ≠ 0) ∧
        (sat ↔ ∃ Y ∈ L, Y.rank = 1) ∧
        (¬sat → ∀ Y ∈ L, Y ≠ 0 → ((3*m:ℕ):ℝ)^(1-ε) < (Y.rank:ℝ)) := by
  obtain ⟨K,d,h⟩ := Outer.Penalty.dyadic_basis he hu
  refine ⟨K,d,?_⟩
  intro s
  obtain ⟨k,hk,hn,D,hD⟩ := h s
  let m := 2^k
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m,hm,hk,hn,?_⟩
  intro F f hf
  obtain ⟨U,_,hU⟩ := hD F
  let G := fun X => Outer.Penalty.chooseBasis D U (Outer.Penalty.formula X)
  refine ⟨G,?_,?_⟩
  · intro j
    cases hj : D j with
    | always =>
      left
      intro X Y i
      simp only [G,Outer.Penalty.chooseBasis,hj,Outer.Routing.Flag.live]
    | read a b c u v w p =>
      refine Or.inr ⟨(a,b,c,u,v,w),?_⟩
      intro X Y hx i
      cases p <;> cases hy : Y (a,b,c,u,v,w) <;>
        simp [G,Outer.Penalty.chooseBasis,hj,Outer.Routing.Flag.live,
          Outer.Penalty.formula,hx,hy]
  intro X
  obtain ⟨hI,H⟩ := hU (Outer.Penalty.formula X)
  let i : Fin m := ⟨0,hm⟩
  refine ⟨hI,⟨G X (i,i),Submodule.subset_span (Set.mem_range_self (i,i)),hI.ne_zero (i,i)⟩,
    ⟨H.1,?_⟩,H.2⟩
  rintro ⟨Y,hY,hr⟩
  by_contra hns
  have hy : Y ≠ 0 := by intro hz; rw [hz,Matrix.rank_zero] at hr; omega
  have hg := H.2 hns Y hY hy
  have hpos : (1:ℝ) ≤ ((3*m:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*m by omega)
  rw [hr,Nat.cast_one] at hg
  exact hg.not_ge (Real.one_le_rpow hpos (by linarith))

#print axioms Outer.explicit_promise
