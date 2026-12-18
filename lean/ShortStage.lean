import PlanLayout
open Module TableCode
open scoped Classical
noncomputable section
namespace Shortening

abbrev Tag (K : Type) := Fin 4 → K

structure Stage (K : Type) [Field K] where
  I : Type
  J : Type
  P : Type
  V : Type
  fi : Fintype I
  fj : Fintype J
  fp : Fintype P
  fv : Fintype V
  ni : Nonempty I
  [add : AddCommGroup V]
  [modK : Module K V]
  code : Program K V (Tag K) I J P

attribute [instance] Stage.fi Stage.fj Stage.fp Stage.fv Stage.ni Stage.add Stage.modK

variable {K : Type} [Field K] {q k p d t len cap : ℕ} {μ : ℝ}

theorem split_size (i j g q k : ℕ) (hq : 1 ≤ q) :
    let n := i + g + j * (2 * (k+1+k))
    let e := g + j + j * (2 * (k*2+1))
    n*q + (n*(q*q) + e*q) + n*q*2 ≤ 20*q^2*(k+1)*(i+j+g) := by
  intro n e
  have h : 4*n+e ≤ 20*(k+1)*(i+j+g) := by
    unfold n e
    ring_nf
    omega
  have hq' : q ≤ q^2 := by nlinarith
  calc
    _ = n*q^2 + (3*n+e)*q := by ring
    _ ≤ n*q^2 + (3*n+e)*q^2 := by gcongr
    _ = (4*n+e)*q^2 := by ring
    _ ≤ 20*(k+1)*(i+j+g)*q^2 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

namespace Stage
variable (H : Stage K)

def width := finrank K H.V
def tables := Fintype.card H.I
def count := H.tables + Fintype.card H.J + Fintype.card H.P
def checks := H.code.system

theorem tables_le : H.tables ≤ H.count := by unfold count; omega

variable [Fintype K]

def build (Z : Plan H.code k) (O : Observation K H.V (Fin (d+t) → K) d t) : Stage K where
  I := Node H.I H.J H.P k × K
  J := Network.Compare K (Node H.I H.J H.P k) (LinkId H.J H.P k)
  P := Network.Guard K (Node H.I H.J H.P k)
  V := (Fin (d+t) → K) × Tag K
  fi := inferInstance
  fj := inferInstance
  fp := inferInstance
  fv := inferInstance
  ni := inferInstance
  add := inferInstance
  modK := inferInstance
  code := Z.compile O

theorem build_width (Z : Plan H.code k) (O : Observation K H.V (Fin (d+t) → K) d t) :
    (H.build Z O).width = d+t+4 := by
  change finrank K ((Fin (d+t) → K) × (Fin 4 → K)) = _
  rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]

theorem build_size (Z : Plan H.code k) (O : Observation K H.V (Fin (d+t) → K) d t) :
    (H.build Z O).count ≤ 20*(Fintype.card K)^2*(k+1)*H.count := by
  let N := Node H.I H.J H.P k
  let E := LinkId H.J H.P k
  change Fintype.card (N × K) + Fintype.card (Network.Compare K N E) +
    Fintype.card (Network.Guard K N) ≤ _
  simp only [N,E,Network.Compare,Network.Guard,Node,LinkId,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_bool,Fintype.card_option,Fintype.card_fin]
  exact split_size (Fintype.card H.I) (Fintype.card H.J) (Fintype.card H.P) (Fintype.card K) k
    Fintype.card_pos

theorem build_tables (Z : Plan H.code k) (O : Observation K H.V (Fin (d+t) → K) d t) :
    H.tables ≤ (H.build Z O).tables := by
  let f : H.I → Node H.I H.J H.P k × K := fun i => (Plan.base i,0)
  exact Fintype.card_le_of_injective f fun i j he =>
    Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst he))

/-- Construct one replacement with no unspecified layout. The input
predicate tests may use any four linear measurements. -/
theorem shorten [CharP K p] (hw : H.width = d+t+t)
    (hl : 2*H.width+2 ≤ len) (hr : Room K p d t cap μ) :
    ∃ S : Stage K, S.width = d+t+4 ∧ H.tables ≤ S.tables ∧
      S.count ≤ 20*(Fintype.card K)^2*(H.width+1)*H.count ∧
      Transport.Replacement S.checks H.checks len cap μ := by
  let _ : FiniteDimensional K H.V := Module.Finite.of_finite
  let O := observe (K:=K) (Nat.zero_lt_of_lt hr.depth) hr.degree (polynomialBasis hw)
  let s : K →ₗ[K] Tag K := LinearMap.pi fun _ => LinearMap.id
  let r : Tag K →ₗ[K] K := LinearMap.proj 0
  obtain ⟨Z⟩ := plan_exists H.code (show finrank K H.V ≤ H.width from le_rfl) s r (fun _ => rfl)
  exact ⟨H.build Z O,H.build_width Z O,H.build_tables Z O,H.build_size Z O,
    Z.replacement O hl hr⟩

theorem entries :
    Fintype.card (H.I × H.V) = H.tables * (Fintype.card K)^H.width := by
  rw [Fintype.card_prod,Module.card_eq_pow_finrank (K:=K) (V:=H.V)]
  rfl

end Stage
end Shortening
#print axioms Shortening.Stage.shorten
#print axioms Shortening.Stage.entries
