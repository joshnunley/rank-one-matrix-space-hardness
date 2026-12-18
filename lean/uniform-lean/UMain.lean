import UPrime

/- Explicit proof obligations for the two remaining constructions. -/
namespace HardRank
open Outer.Parameters
noncomputable section

/-- Access to the initial parameters. No data in this record depends
    on a satisfying assignment or on advice. -/
structure Scaled (a : ℕ) (u b p q : Instance → ℕ) : Prop where
  good : ∀ z, Scale a (b z) (p z) (q z) (u z)
  fits : ∀ z, z.vars ≤ b z ^ b z
  index : NatCan inputs u
  base : NatCan inputs b
  first : NatCan inputs p
  second : NatCan inputs q
  bound : NatCan inputs (fun z => p z ^ ((a+14)*b z))

def AtStart (a : ℕ) :=
  ∀ (u b p q : Instance → ℕ) [∀ z, Fact (p z).Prime] [∀ z, Fact (q z).Prime],
    Scaled a u b p q →
    ∃ D : (z : Instance) → Deck (ZMod (q z)),
      Readable inputs (fun z => residue (q z)) D ∧
      ∀ z, Seed (D z) a (b z) (p z) (Sat z)

def Advance :=
  ∀ (q : Instance → ℕ) [∀ z, Fact (q z).Prime], NatCan inputs q →
    ∃ R : (z : Instance) → Rule (ZMod (q z)) (q z),
      Feasible inputs (fun z => residue (q z)) R

theorem main_of_steps (init : ∀ a, 1 ≤ a → AtStart a) (steps : Advance) : Original := by
  intro F f fin w enc ε he hu
  obtain ⟨a,ha,ha'⟩ := exponent he
  let u (z : Instance) := index a (z.vars^a)
  let b (z : Instance) := base (u z)
  let p (z : Instance) := (primes (u z)).1
  let q (z : Instance) := (primes (u z)).2
  have hscale : Scaled a u b p q := by
    have hv : NatCan inputs Instance.vars := inputs.arg.left
    obtain ⟨hi,hb,_,hp,hq,_,hl⟩ := scales_can (hv.pow a) ha
    refine ⟨fun z => (search ha (z.vars^a)).1,?_,hi,hb,hp,hq,hl⟩
    exact fun z => (Nat.le_self_pow (by omega : a ≠ 0) z.vars).trans (search ha (z.vars^a)).2.1
  let : ∀ z, Fact (p z).Prime := fun z => ⟨(hscale.good z).first⟩
  let : ∀ z, Fact (q z).Prime := fun z => ⟨(hscale.good z).second⟩
  obtain ⟨D,hd,hs⟩ := init a ha u b p q hscale
  obtain ⟨R,hr⟩ := steps q hscale.second
  exact rank_reduction (K:=fun z => ZMod (q z)) (R:=R) enc he hu ha ha'
    (fun z => ZMod.card (q z)) (prime_ops hscale.second) hr hd hs

end
end HardRank
#print axioms HardRank.main_of_steps
