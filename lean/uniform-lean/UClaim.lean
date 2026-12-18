import UProblem
import Unpacked

/- Optional stronger output format. The advice theorem is nonuniform.
   The uniform dense-basis theorem imports only UProblem. -/
namespace HardRank
open Outer Outer.Penalty DistanceRank
noncomputable section

def entryCount (m w : ℕ) := (m*m) * ((3*m) * ((3*m)*w))

def entryOrder (m w : ℕ) : Index m w ≃ Fin (entryCount m w) :=
  let e := Equiv.refl (Fin m)
  let r := Equiv.refl (Fin (3*m))
  times (times e e) (times r (times r (Equiv.refl (Fin w))))

theorem entryCount_eq (m w : ℕ) : entryCount m w = 9*w*m^4 := by
  unfold entryCount; ring

abbrev BasisArray (F : Type) (m : ℕ) :=
  Fin m × Fin m → Matrix (Fin (3*m)) (Fin (3*m)) F

variable {F : Type} {m w : ℕ}

/-- Print the side, then the entries in (basis row, basis column, matrix row,
    matrix column, field bit) order. No external description is used. -/
def target (enc : F ↪ (Fin w → Bool)) (B : BasisArray F m) : V :=
  .pair (.num (3*m)) (V.word (flatten (entryOrder m w) (signal enc B)))

theorem target_inj (enc : F ↪ (Fin w → Bool)) : Function.Injective (target (m:=m) enc) := by
  intro B C h
  have e := flatten_inj (V.word_inj (V.pair.inj h).2)
  funext a i j
  apply enc.injective
  funext k
  exact congrFun e (a,i,j,k)

theorem target_size (enc : F ↪ (Fin w → Bool)) (B : BasisArray F m) :
    3*m+5+27*w*m^4 ≤ (target enc B).weight ∧ (target enc B).weight ≤ 3*m+5+36*w*m^4 := by
  have h := V.word_size (flatten (entryOrder m w) (signal enc B))
  have l : (flatten (entryOrder m w) (signal enc B)).length = 9*w*m^4 :=
    List.length_ofFn.trans (entryCount_eq _ _)
  rw [l] at h
  simp only [target,V.weight_pair,V.weight_num]
  rw [show 27*w*m^4 = 3*(9*w*m^4) by ring, show 36*w*m^4 = 4*(9*w*m^4) by ring]
  omega

variable [Field F]

def Systematic (B : BasisArray F m) : Prop :=
  ∀ ij i j, B ij (row m i) (row m j) = Matrix.single ij.1 ij.2 (1:F) i j

/-- Both sides of the promise, without a hardness premise. -/
def Correct (ε : ℝ) (z : Instance) (B : BasisArray F m) : Prop :=
  LinearIndependent F B ∧
  let L := Submodule.span F (Set.range B)
  (∃ Y ∈ L, Y ≠ 0) ∧
  (Sat z ↔ ∃ Y ∈ L, Y.rank = 1) ∧
  (¬Sat z → ∀ Y ∈ L, Y ≠ 0 → ((3*m:ℕ):ℝ)^(1-ε) < (Y.rank:ℝ))

/-- The public uniform target. Both the program and the cost polynomial
    precede the input. Values encode all their bits by V.bits. -/
def Uniform (enc : F ↪ (Fin w → Bool)) (ε : ℝ) : Prop :=
  ∃ (p : Prog) (time : Budget), ∀ z : Instance,
    (p.run (source z)).2 ≤ time.eval (source z).bits.length ∧
    ∃ j : ℕ, z.vars ≤ 2^j ∧ ∃ B : BasisArray F (2^j),
      (p.run (source z)).1 = target enc B ∧ Systematic B ∧ Correct ε z B

def Stronger : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (w : ℕ) (enc : F ↪ (Fin w → Bool))
    (ε : ℝ), 0 < ε → ε < 1 → Uniform enc ε

def Good (enc : F ↪ (Fin w → Bool)) (ε : ℝ) {s : ℕ} (m : ℕ)
    (W : Index m w → Wire s) : Prop :=
  ∀ X : Bit s → Bool, ∃ B : BasisArray F m,
    (∀ k, Wire.read X (W k) = signal enc B k) ∧ Systematic B ∧ Correct ε ⟨s,X⟩ B

/-- Bridge from the older statement to the exact promise. -/
theorem correct_of_sep {ε : ℝ} {z : Instance} {B : BasisArray F m}
    (hu : ε < 1) (hm : 0 < m) (hI : LinearIndependent F B)
    (hs : Outer.Separates (Submodule.span F (Set.range B)) ε (Sat z)) : Correct ε z B := by
  let i : Fin m := ⟨0,hm⟩
  refine ⟨hI,⟨B (i,i), Submodule.subset_span (Set.mem_range_self (i,i)),hI.ne_zero (i,i)⟩,
    ⟨hs.1,?_⟩,hs.2⟩
  rintro ⟨Y,hY,hr⟩
  by_contra hn
  have hg := hs.2 hn Y hY (by intro e; simp [e] at hr)
  have hpos : (1:ℝ) ≤ ((3*m:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*m by omega)
  rw [hr,Nat.cast_one] at hg
  -- The lower threshold is at least one for 0 < ε < 1.
  exact hg.not_ge (Real.one_le_rpow hpos (by linarith))

/-- A polynomial-size projection exists. This is not the Uniform claim. -/
theorem advice [Finite F] (enc : F ↪ (Fin w → Bool)) {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ j : ℕ, s ≤ 2^j ∧ 3*2^j ≤ (K+s)^d ∧
      ∃ W : Index (2^j) w → Wire s, Good enc ε (2^j) W := by
  obtain ⟨K,d,h⟩ := dyadic_basis he hu
  refine ⟨K,d,?_⟩
  intro s
  obtain ⟨j,hs,hm,D,hD⟩ := h s
  obtain ⟨U,ht,hU⟩ := hD F
  refine ⟨j,hs,hm,project D U enc,?_⟩
  intro X
  obtain ⟨hi,hg⟩ := hU (formula X)
  exact ⟨chooseBasis D U (formula X),bits D U enc X,fun ij i k => ht ij _ i k,
    correct_of_sep hu (by positivity) hi hg⟩

end
end HardRank
#print axioms HardRank.target_inj
#print axioms HardRank.advice
