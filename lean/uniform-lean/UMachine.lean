import USimulate

namespace HardRank

theorem Budget.cap (p : Budget) : ∃ c k : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n+1)^k := by
  induction p with
  | var => exact ⟨1,1,fun n => by simp [eval]⟩
  | con m => exact ⟨m,0,fun n => by simp [eval]⟩
  | plus p q ih jh =>
    obtain ⟨c,i,hi⟩ := ih
    obtain ⟨d,j,hj⟩ := jh
    refine ⟨c+d,i+j,fun n => ?_⟩
    rw [eval,add_mul]
    exact Nat.add_le_add
      ((hi n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))))
      ((hj n).trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))))
  | times p q ih jh =>
    obtain ⟨c,i,hi⟩ := ih
    obtain ⟨d,j,hj⟩ := jh
    refine ⟨c*d,i+j,fun n => ?_⟩
    rw [eval,pow_add,mul_mul_mul_comm c d]
    exact Nat.mul_le_mul (hi n) (hj n)

theorem dense_unique {F : Type} {w N k M j : ℕ} (enc : F ↪ (Fin w → Bool))
    {B : Fin k → Matrix (Fin N) (Fin N) F} {A : Fin j → Matrix (Fin M) (Fin M) F}
    (h : (dense enc B).bits = (dense enc A).bits) : N = M ∧ k = j ∧ HEq B A := by
  have e := V.bits_injective h
  have hN : N = M := V.num.inj (V.pair.inj e).1
  have hk : k = j := V.num.inj (V.pair.inj (V.pair.inj e).2).1
  subst M j
  exact ⟨rfl,rfl,heq_of_eq (dense_inj enc e)⟩

/-- One deterministic finite controller on a fixed number of binary stacks.
    Its halting configuration contains exactly the printed basis, including
    its dimensions. Each clock tick operates on one stack. -/
theorem Named.machine_rank_one_gap (F : Type) [Field F] [Finite F]
    (w : ℕ) (enc : F ↪ (Fin w → Bool)) (ε : ℝ) (he : 0 < ε) (hu : ε < 1) :
    ∃ (d : ℕ) (M : Stack.Machine d) (c k : ℕ), ∀ C : Named,
      ∃ (N r : ℕ) (B : Fin r → Matrix (Fin N) (Fin N) F),
        M.tick^[c * (C.input.bits.length + 1)^k]
          (some M.entry,Stack.Memory.initial d C.input.bits) =
          (none,Stack.Memory.initial d (dense enc B).bits) ∧
        1 < N ∧ 0 < r ∧ LinearIndependent F B ∧
        let L := Submodule.span F (Set.range B)
        (∃ Y ∈ L, Y ≠ 0) ∧
        (C.sat ↔ ∃ Y ∈ L, Y.rank = 1) ∧
        (¬C.sat → ∀ Y ∈ L, Y ≠ 0 → (N:ℝ)^(1-ε) < (Y.rank:ℝ)) := by
  obtain ⟨p,t,h⟩ := Named.rank_one_gap F w enc ε he hu
  obtain ⟨c,k,hc⟩ := (Budget.times (.con 100) t).cap
  refine ⟨Stack.banks p,Stack.machine p,c,k,fun C => ?_⟩
  obtain ⟨ha,N,r,B,hb,hr⟩ := h C
  have ht := Stack.simulate p C.input ((Nat.mul_le_mul_left 100
    (ha.trans (t.mono C.input_length.1))).trans (hc C.input.bits.length))
  rw [hb] at ht
  exact ⟨N,r,B,ht,hr⟩

end HardRank

#print axioms HardRank.Budget.cap
#print axioms HardRank.dense_unique
#print axioms HardRank.Named.machine_rank_one_gap
