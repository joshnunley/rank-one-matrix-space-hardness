import FiniteReduction
import UTable

namespace HardRank
open DistanceRank
noncomputable section

/- Incidence vectors. The index order is shared with the separate
   one-bit projection theorem. -/
open Outer.Penalty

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

def feed (z : Instance) : List V :=
  (flatten (bitOrder z.vars) z.clauses).map V.bit

variable {F : Type} {n d w : ℕ}

theorem V.tab_inj {f g : Fin d → V} (h : V.tab f = V.tab g) : f = g :=
  List.ofFn_inj.mp (V.list_inj h)

/-- Ordinary output. Header (side, list length), then exactly that many
    matrices, each written by row, column and field bit. -/
def dense (enc : F ↪ (Fin w → Bool)) (B : Fin d → Square F n) : V :=
  .pair (.num n) (.pair (.num d)
    (.tab (fun k => .tab (fun i => .tab (fun j => .tab (fun b => .bit (enc (B k i j) b)))))))

theorem dense_inj (enc : F ↪ (Fin w → Bool)) :
    Function.Injective (dense (n:=n) (d:=d) enc) := by
  intro B C h
  have e := V.tab_inj (V.pair.inj (V.pair.inj h).2).2
  funext k i j
  apply enc.injective
  funext b
  have g := congrFun (V.tab_inj (congrFun (V.tab_inj (congrFun (V.tab_inj
    (congrFun e k)) i)) j)) b
  change V.bit (enc (B k i j) b) = V.bit (enc (C k i j) b) at g
  cases e1 : enc (B k i j) b <;> cases e2 : enc (C k i j) b <;> simp_all [V.bit]

theorem V.tab_fixed {f : Fin d → V} {k : ℕ} (h : ∀ i, (f i).weight = k) :
    (V.tab f).weight = 2 + d*(1+k) := by
  induction d with
  | zero => simp [V.tab,V.list]
  | succ d ih =>
    rw [V.tab,List.ofFn_succ,V.list,V.weight_pair,h]
    have t := ih (f:=fun i => f i.succ) (fun _ => h _)
    rw [V.tab] at t
    rw [t,Nat.succ_mul]; omega

theorem dense_size (enc : F ↪ (Fin w → Bool)) (B : Fin d → Square F n) :
    n+d ≤ (dense enc B).weight ∧
    (dense enc B).weight ≤ 1+(n+2)+(1+(d+2)+(2+d*(1+(2+n*(1+(2+n*(1+(2+w*(1+3))))))))) := by
  simp only [dense,V.weight_pair,V.weight_num]
  constructor
  · omega
  · apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    apply V.tab_weight
    intro k
    apply V.tab_weight
    intro i
    apply V.tab_weight
    intro j
    apply V.tab_weight
    intro b
    cases enc (B k i j) b <;> simp [V.bit]

variable [Field F]

def Solves (ε : ℝ) (z : Instance) (B : Fin d → Square F n) :=
  1 < n ∧ 0 < d ∧ LinearIndependent F B ∧
  let L := Submodule.span F (Set.range B)
  (∃ Y ∈ L, Y ≠ 0) ∧
  (Sat z ↔ ∃ Y ∈ L, Y.rank = 1) ∧
  (¬Sat z → ∀ Y ∈ L, Y ≠ 0 → (n:ℝ)^(1-ε) < (Y.rank:ℝ))

/-- The main uniform problem, without the optional extra constraints on
    individual output bits. Running time is measured against input bits. -/
def Explicit (enc : F ↪ (Fin w → Bool)) (ε : ℝ) :=
  ∃ (p : Prog) (time : Budget), ∀ z : Instance,
    (p.run (source z)).2 ≤ time.eval (source z).bits.length ∧
    ∃ (n d : ℕ) (B : Fin d → Matrix (Fin n) (Fin n) F),
      (p.run (source z)).1 = dense enc B ∧ Solves ε z B

def Original : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (w : ℕ) (enc : F ↪ (Fin w → Bool))
    (ε : ℝ), 0 < ε → ε < 1 → Explicit enc ε

theorem solves_of_sep {z : Instance} {ε : ℝ} (hu : ε < 1)
    {B : Fin d → Square F n} (hn : 1 < n) (hd : 0 < d) (hi : LinearIndependent F B)
    (hs : Outer.Separates (Submodule.span F (Set.range B)) ε (Sat z)) : Solves ε z B := by
  let i : Fin d := ⟨0,hd⟩
  refine ⟨hn,hd,hi,⟨B i,Submodule.subset_span (Set.mem_range_self i),hi.ne_zero i⟩,
    ⟨hs.1,?_⟩,hs.2⟩
  rintro ⟨Y,hY,hr⟩
  by_contra h
  have hg := hs.2 h Y hY (by intro e; simp [e] at hr)
  rw [hr,Nat.cast_one] at hg
  exact hg.not_ge (Real.one_le_rpow (by exact_mod_cast hn.le) (by linarith))

abbrev inputs := View.raw source

theorem explicit_of_can {enc : F ↪ (Fin w → Bool)} {ε : ℝ}
    {n d : Instance → ℕ} (B : (z : Instance) → Fin (d z) → Square F (n z))
    (hb : Can inputs fun z => dense enc (B z)) (hs : ∀ z, Solves ε z (B z)) :
    Explicit enc ε := by
  obtain ⟨p,hp,t,ht⟩ := hb
  exact ⟨p,t,fun z => ⟨by rw [V.length_bits]; exact ht z,_,_,B z,hp z,hs z⟩⟩

end
end HardRank
#print axioms HardRank.source_inj
#print axioms HardRank.dense_inj
#print axioms HardRank.explicit_of_can
