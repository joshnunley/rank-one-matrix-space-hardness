import UTime
import Unpacked

/- Problem definition and exact bit order. The uniform reduction is a proposition.
   This file does NOT assert it. It proves the encoding and the mathematical
   (nonuniform) part, including the systematic submatrix and dyadic witness. -/
namespace HardRank
open Outer Outer.Penalty DistanceRank
noncomputable section

/-- Left index varies slowest. -/
def times {A B : Type} {m n : ℕ} (e : A ≃ Fin m) (f : B ≃ Fin n) :
    A × B ≃ Fin (m*n) := (Equiv.prodCongr e f).trans finProdFinEquiv

theorem times_val {A B : Type} {m n : ℕ} (e : A ≃ Fin m) (f : B ≃ Fin n) (a : A) (b : B) :
    (times e f (a,b)).val = (e a).val*n+(f b).val := by
  change (f b).val + n*(e a).val = _
  rw [Nat.mul_comm, Nat.add_comm]

def clauseCount (s : ℕ) := s * (s * (s * (2 * (2 * 2))))

def bitOrder (s : ℕ) : Bit s ≃ Fin (clauseCount s) :=
  let e := Equiv.refl (Fin s)
  let b := finTwoEquiv.symm
  times e (times e (times e (times b (times b b))))

theorem clauseCount_eq (s : ℕ) : clauseCount s = 8*s^3 := by
  unfold clauseCount; ring

def entryCount (m w : ℕ) := (m*m) * ((3*m) * ((3*m)*w))

def entryOrder (m w : ℕ) : Index m w ≃ Fin (entryCount m w) :=
  let e := Equiv.refl (Fin m)
  let r := Equiv.refl (Fin (3*m))
  times (times e e) (times r (times r (Equiv.refl (Fin w))))

theorem entryCount_eq (m w : ℕ) : entryCount m w = 9*w*m^4 := by
  unfold entryCount; ring

def flatten {A : Type} {n : ℕ} (e : A ≃ Fin n) (f : A → Bool) : List Bool :=
  List.ofFn fun i => f (e.symm i)

theorem flatten_inj {A : Type} {n : ℕ} {e : A ≃ Fin n} {f g : A → Bool}
    (h : flatten e f = flatten e g) : f = g := by
  have hh := List.ofFn_inj.mp h
  funext i
  simpa using congrFun hh (e i)

structure Instance where
  vars : ℕ
  clauses : Bit vars → Bool

def Sat (z : Instance) : Prop :=
  ∃ x : Fin z.vars → Bool, ∀ i j k a b c, z.clauses (i,j,k,a,b,c) = true →
    x i = a ∨ x j = b ∨ x k = c

def source (z : Instance) : V :=
  .pair (.num z.vars) (V.word (flatten (bitOrder z.vars) z.clauses))

theorem source_inj : Function.Injective source := by
  rintro ⟨s,X⟩ ⟨t,Y⟩ h
  simp only [source,V.pair.injEq,V.num.injEq] at h
  obtain ⟨rfl,h⟩ := h
  rw [flatten_inj (V.word_inj h)]

theorem source_size (z : Instance) :
    z.vars + 5 + 24*z.vars^3 ≤ (source z).weight ∧
    (source z).weight ≤ z.vars + 5 + 32*z.vars^3 := by
  have h := V.word_size (flatten (bitOrder z.vars) z.clauses)
  have l : (flatten (bitOrder z.vars) z.clauses).length = 8*z.vars^3 :=
    List.length_ofFn.trans (clauseCount_eq _)
  rw [l] at h
  simp only [source,V.weight_pair,V.weight_num]
  omega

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
#print axioms HardRank.source_inj
#print axioms HardRank.target_inj
#print axioms HardRank.advice
