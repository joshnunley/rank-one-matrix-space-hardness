import InitialDecode
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer

variable {Q T I : Type} [Field Q] [Field T] [Fintype Q] [Fintype T] [Fintype I]
    {b h p q l cap L m r : ℕ} {ν β μ : ℝ}

/-- One system, with every ordering of the entries and every choice
of field for the parity checks. -/
def Gap (H : Stage Q) (cap : ℕ) (P : Prop) :=
  ∀ (F : Type) [Field F] (n : ℕ) (e : H.I × H.V ≃ Fin n) (G : ℝ),
    (H.tables:ℝ)*G ≤ cap →
    (P → ∃ v ∈ code F e H.checks, v ≠ 0 ∧ wt v ≤ H.tables) ∧
    (¬ P → ∀ v ∈ code F e H.checks, v ≠ 0 → (H.tables:ℝ)*G < (wt v:ℝ))

omit [Fintype Q] in
theorem sequence_gap (Y : ℕ → Stage Q) (P : Prop) (hμ : 0 ≤ μ)
    (he : μ * (2*cost (lengthBound L))^r ≤ β)
    (hw : ∀ j < r, Stage.Replace L cap μ (Y j) (Y (j+1)))
    (hyes : P → ∃ x, Consistent (Y r).checks x)
    (hno : ∀ (F : Type) [Field F], ∀ M : ℕ, 0 < M → M ≤ cap →
      Within F (Y r).checks M (β*M) → P) : Gap (Y 0) cap P := by
  let H := fun j => (Y j).checks
  intro F f n e G hc
  have hs : 1 ≤ cost (lengthBound L) := by unfold cost; linarith [Nat.cast_nonneg (α:=ℝ) (lengthBound L)]
  exact distance_from_tables H F e P hs hμ he hc
    (fun h => through_rounds H hw (hyes h)) (step H F hμ (fun j hj => (hw j hj).wired)) (hno F)

theorem finite_gap (Q : Type) [Field Q] [Fintype Q] [CharP Q q] [CharP T p]
    (C : ClauseSet I) (hi : Fintype.card I ≤ b^b) (hq : Fintype.card T ≤ Fintype.card Q)
    (a : Ready T b h p l cap ν β)
    (hs : Schedule Q q cap L μ (initial b h (Fintype.card T)) m r)
    (hμ : 0 ≤ μ) (he : μ * (2*cost (lengthBound L))^r ≤ β) :
    ∃ H : Stage Q, H.width = m ∧ (Fintype.card T)^(3*b) ≤ H.tables ∧
      H.count ≤ (growth (Fintype.card Q) L)^r * gross b h (Fintype.card T) ∧
      Gap H cap (∃ x, Satisfies C x) := by
  obtain ⟨H,hw,ht,hc,hyes,hno⟩ := compile Q C hi hq a
  obtain ⟨Y,rfl,h0,h1,h2,h3⟩ := Stage.sequence hs H hw
  exact ⟨Y 0,h0,ht.trans h1,h2.trans (Nat.mul_le_mul_left _ hc),
    sequence_gap Y _ hμ he h3 hyes hno⟩

def Separates {F : Type} [Field F] {n : ℕ} (L : Submodule F (Square F n)) (ε : ℝ) (P : Prop) :=
  (P → ∃ X ∈ L, X.rank = 1) ∧
  (¬ P → ∀ X ∈ L, X ≠ 0 → (n : ℝ)^(1-ε) < (X.rank:ℝ))

/-- Every sufficiently long system with this distance promise works
for the rank reduction. -/
theorem rank_gap (F : Type) [Field F] [Finite F] {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {Q : Type} [Field Q] (H : Stage Q) (e : H.I × H.V ≃ Fin n),
      ∃ L : Submodule F (Square F n),
        Transfers (code F e H.checks) H.tables (Nat.clog (Nat.card F) (n*n+1)) L ∧
        ∀ (P : Prop) (cap : ℕ), Gap H cap P → (H.tables:ℝ)*(n:ℝ)^(1-ε/2) ≤ cap →
          Separates L ε P := by
  filter_upwards [asymptotic_transfer F he hu] with n hn
  intro Q fq H e
  obtain ⟨L,hL,h1,h2⟩ := hn (code F e H.checks) H.tables (show 0 < Fintype.card H.I from Fintype.card_pos)
  refine ⟨L,hL,?_⟩
  intro P cap hP hcap
  obtain ⟨hy,hn⟩ := hP F n e _ hcap
  exact ⟨fun h => h1 (hy h),fun h => h2 (hn h)⟩

end Outer
#print axioms Outer.finite_gap
#print axioms Outer.rank_gap
