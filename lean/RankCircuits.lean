import SignedCircuit
open AxisFit DistanceRank
open Outer.Penalty
namespace Outer.Circuit

variable {F : Type} [Field F] {s m w g : ℕ} {ε : ℝ}

def SAT (c : Graph (Bit s) g) :=
  ∀ X : Bit s → Bool, c.run X = true ↔ ∃ x, Satisfies (formula X) x

/-- The circuit is constrained only on the indicated promise,
on independent lists of exactly m² matrices on side 3m. -/
def RankSolver (enc : F ↪ (Fin w → Bool)) (ε : ℝ) (c : Graph (Index m w) g) :=
  ∀ B : Fin m × Fin m → Square F (3*m), LinearIndependent F B →
    let L := Submodule.span F (Set.range B)
    ((∃ Y ∈ L, Y.rank = 1) → c.run (signal enc B) = true) ∧
    ((∀ Y ∈ L, Y ≠ 0 → ((3*m:ℕ):ℝ)^(1-ε) < (Y.rank:ℝ)) → c.run (signal enc B) = false)

/-- Every graph for the rank promise transfers with no new AND gates.
The rewiring is fixed before the solving graph is supplied. -/
theorem exact (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ j : ℕ, s ≤ 2^j ∧ 3*2^j ≤ (K+s)^d ∧
    ∀ (F : Type) [Field F] [Finite F] (w : ℕ) (enc : F ↪ (Fin w → Bool)),
      ∃ f : Index (2^j) w → Edge (Bit s), ∀ g (c : Graph (Index (2^j) w) g),
        RankSolver enc ε c → SAT (c.plug f) := by
  obtain ⟨K,d,h⟩ := dyadic_bits he hu
  refine ⟨K,d,?_⟩
  intro s
  obtain ⟨j,hs,hm,hj⟩ := h s
  refine ⟨j,hs,hm,?_⟩
  intro F f hf w enc
  obtain ⟨_,out,hout⟩ := hj F w enc
  refine ⟨edge ∘ out,?_⟩
  intro g c hc X
  obtain ⟨B,hB,hlin,hgap⟩ := hout X
  have heq : (fun i => ((edge ∘ out) i).value X) = signal enc B :=
    funext fun i => (edge_eq X (out i)).trans (hB i)
  rw [Graph.rewire,heq]
  constructor
  · intro hy
    by_contra hn
    exact Bool.noConfusion (hy.symm.trans ((hc B hlin).2 (hgap.2 hn)))
  exact fun hs => (hc B hlin).1 (hgap.1 hs)

def SmallSAT := ∃ a b : ℕ, ∀ s : ℕ, ∃ g : ℕ, g ≤ (a+s)^b ∧
    ∃ c : Graph (Bit s) g, SAT c

def SmallRank (enc : F ↪ (Fin w → Bool)) (ε : ℝ) := ∃ a b : ℕ, ∀ j : ℕ, ∃ g : ℕ,
    g ≤ (a+3*2^j)^b ∧ ∃ c : Graph (Index (2^j) w) g, RankSolver enc ε c

theorem polynomial_transfer [Finite F] (enc : F ↪ (Fin w → Bool))
    (he : 0 < ε) (hu : ε < 1) (h : SmallRank enc ε) : SmallSAT := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨K,d,hex⟩ := exact he hu
  refine ⟨a+K+2,(d+1)*b,?_⟩
  intro s
  obtain ⟨j,_,hm,hh⟩ := hex s
  obtain ⟨f,hf⟩ := hh F w enc
  obtain ⟨g,hg,c,hc⟩ := h j
  refine ⟨g,?_,_,hf g c hc⟩
  rw [pow_mul]
  apply hg.trans
  apply Nat.pow_le_pow_left
  have h1 : 3*2^j ≤ (a+K+2+s)^d := hm.trans (Nat.pow_le_pow_left (by omega) _)
  have h2 := Nat.one_le_pow d (a+K+2+s) (by omega)
  rw [pow_succ]
  nlinarith

end Outer.Circuit
#print axioms Outer.Circuit.exact
#print axioms Outer.Circuit.polynomial_transfer
