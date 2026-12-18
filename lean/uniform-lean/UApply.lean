import UClaim
import UTable

namespace HardRank
open Outer.Penalty
noncomputable section

def code {s : ℕ} : Wire s → V
  | .const b => .bit b
  | .input i b => .pair (.num (bitOrder s i).val) (.bit b)

def feed (z : Instance) : List V :=
  (flatten (bitOrder z.vars) z.clauses).map V.bit

def evaluate (z : Instance) (v : V) : V :=
  if v.tag = 0 then v
  else if (V.list ((feed z).drop v.left.value)).left.value = 0
    then (if v.right.value = 0 then V.num 1 else V.num 0)
    else v.right

theorem evaluate_ok (z : Instance) (v : Wire z.vars) :
    evaluate z (code v) = V.bit (Wire.read z.clauses v) := by
  cases v with
  | const b => rfl
  | input i b =>
    have e : (V.list ((feed z).drop (bitOrder z.vars i).val)).left = V.bit (z.clauses i) := by
      simp only [feed,flatten,List.map_ofFn,V.tab_get,Function.comp_apply,Equiv.symm_apply_apply]
    simp only [evaluate,code,V.tag,one_ne_zero,↓reduceIte,V.left_pair,V.value_num,e,V.right_pair]
    cases b <;> cases h : z.clauses i <;> simp [V.bit, Wire.read,h]

theorem can_evaluate {X : Type} {A : View X} {z : X → Instance} {v : X → V}
    (hx : Can A fun x => source (z x)) (hv : Can A v) :
    Can A fun x => evaluate (z x) (v x) :=
  Can.ifZero hv.tag hv
    (Can.ifZero (Can.drop (l:=fun x => feed (z x)) hx.right hv.left.value).left.value
      (Can.ifZero hv.right.value (A.lit 1) (A.lit 0)) hv.right)

variable {w : ℕ} {F : Type} [Field F] {enc : F ↪ (Fin w → Bool)} {ε : ℝ}

/-- One record for a given length. There is no field data or matrix choice
    available to the evaluator beyond the displayed table. -/
structure Plan (enc : F ↪ (Fin w → Bool)) (ε : ℝ) (s : ℕ) where
  j : ℕ
  dom : s ≤ 2^j
  wires : Index (2^j) w → Wire s
  ok : Good enc ε (2^j) wires

namespace Plan
variable {s : ℕ}
def m (a : Plan enc ε s) := 2^a.j
def cells (a : Plan enc ε s) (k : Fin (entryCount a.m w)) :=
  code (a.wires ((entryOrder a.m w).symm k))
def print (a : Plan enc ε s) := V.pair (.num a.m) (V.tab a.cells)

def read (a : Plan enc ε s) (X : Bit s → Bool) : V :=
  .pair (.num (3*a.m)) (V.tab (fun k => evaluate ⟨s,X⟩ (a.cells k)))

theorem read_ok (a : Plan enc ε s) (X : Bit s → Bool) :
    ∃ B : BasisArray F (2^a.j), a.read X = target enc B ∧
        Systematic B ∧ Correct ε ⟨s,X⟩ B := by
  obtain ⟨B,h,hb⟩ := a.ok X
  refine ⟨B,?_,hb⟩
  unfold read target V.word flatten
  simp only [V.tab,cells,m,evaluate_ok,h,List.map_ofFn,Function.comp_def]
  rfl

theorem weight (a : Plan enc ε s) :
    a.print.weight ≤ 1 + (a.m+2) + (2 + entryCount a.m w * (1+(clauseCount s+6))) := by
  apply Nat.add_le_add_left
  apply V.tab_weight
  intro i
  unfold cells
  cases a.wires ((entryOrder a.m w).symm i) with
  | const b => cases b <;> simp [code,V.bit]
  | input i b =>
    have := (bitOrder s i).isLt
    cases b <;> simp [code,V.bit] <;> omega

end Plan

theorem can_entryCount {X : Type} {A : View X} {f : X → Nat} (h : NatCan A f) (w : ℕ) :
    NatCan A (fun x => entryCount (f x) w) :=
  ((A.lit (9*w)).mul (h.pow 4)).cong fun x => (entryCount_eq (f x) w).symm

/-- Crucially, this evaluator accepts the input and a printed table, with neither
    implicit field operations nor uncharged access to indices. -/
theorem can_read {X : Type} {A : View X} {z : X → Instance}
    (a : (x : X) → Plan enc ε (z x).vars)
    (hz : Can A fun x => source (z x)) (ha : Can A fun x => (a x).print) :
    Can A fun x => (a x).read (z x).clauses := by
  have hm : NatCan A (fun x => (a x).m) := ha.left
  apply Can.pair ((A.lit 3).mul hm)
  apply Can.tab (can_entryCount hm w)
  intro Y B u i v hi
  exact can_evaluate (z:=fun y => z (u y)) (hz.pull v)
    (Can.tab_get (e:=fun y => (a (u y)).cells) (ha.right.pull v) i hi)

/-- Uniformity is concentrated in construction of the table. -/
def Generator (enc : F ↪ (Fin w → Bool)) (ε : ℝ) :=
  ∃ a : (s : ℕ) → Plan enc ε s, Can View.unary fun s => (a s).print

theorem compose (h : Generator enc ε) : Uniform enc ε := by
  obtain ⟨a,ha⟩ := h
  let A := View.raw source
  have hvars : NatCan A Instance.vars := A.arg.left
  have v : Access View.unary A Instance.vars := ⟨hvars.size,hvars⟩
  obtain ⟨p,hp,t,ht⟩ := can_read (z:=id) (fun z => a z.vars) A.arg (ha.pull v)
  refine ⟨p,t,fun z => ⟨?_,(a z.vars).j,(a z.vars).dom,?_⟩⟩
  · rw [V.length_bits]; exact ht z
  · obtain ⟨B,e,hB⟩ := (a z.vars).read_ok z.clauses
    exact ⟨B,(hp z).trans e,hB⟩

/-- Unconditional result. This gives a single finite evaluator and a family of
    polynomial-length tables. The complexity of constructing them is open here. -/
theorem tables [Finite F] (enc : F ↪ (Fin w → Bool)) (he : 0 < ε) (hu : ε < 1) :
    ∃ a : (s : ℕ) → Plan enc ε s, Small id (fun s => (a s).print.weight) ∧
      ∃ (p : Prog) (t : Budget), ∀ z : Instance,
        let x := V.pair (source z) (a z.vars).print
        (p.run x).2 ≤ t.eval (source z).bits.length ∧
        ∃ B : BasisArray F (2^(a z.vars).j),
          (p.run x).1 = target enc B ∧ Systematic B ∧ Correct ε z B := by
  classical
  obtain ⟨K,d,h⟩ := advice enc he hu
  choose j hdom hside W hW using h
  let a (s : ℕ) : Plan enc ε s := ⟨j s,hdom s,W s,hW s⟩
  have hm : Small id (fun s => (a s).m) := by
    apply (((Small.const _ K).add (Small.input id)).pow d).le
    intro s
    change 2^j s ≤ (K+s)^d
    have := hside s; omega
  have hp : Small id (fun s => (a s).print.weight) := by
    have hb := (Small.const id (9*w)).mul (hm.pow 4)
    have hc := (Small.const id 8).mul ((Small.input id).pow 3)
    apply (((Small.const _ 1).add (hm.add (Small.const _ 2))).add
      ((Small.const _ 2).add (hb.mul ((Small.const _ 1).add (hc.add (Small.const _ 6)))))).le
    intro s
    simpa only [entryCount_eq,clauseCount_eq,id_eq] using (a s).weight
  refine ⟨a,hp,?_⟩
  let R := View.raw source
  have hs : NatCan R Instance.vars := R.arg.left
  let A : View Instance := ⟨R.size,fun z => .pair (source z) (a z.vars).print,
    ((Small.const _ 1).add R.small).add (hs.size.trans (hp.lift Instance.vars))⟩
  obtain ⟨p,hp,t,ht⟩ := can_read (z:=id) (fun z => a z.vars) A.arg.left A.arg.right
  refine ⟨p,t,fun z => ⟨?_,?_⟩⟩
  · rw [V.length_bits]; exact ht z
  · obtain ⟨B,e,hB⟩ := (a z.vars).read_ok z.clauses
    exact ⟨B,(hp z).trans e,hB⟩

end
end HardRank
#print axioms HardRank.tables
#print axioms HardRank.compose
