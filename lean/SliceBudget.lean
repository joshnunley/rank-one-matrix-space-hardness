import SliceSpec
open Finset WeightedTables Shortening TableCode AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T K U I A J D F : Type} [Nonempty T] [Field K] {C : ClauseSet U} {n m B : ℕ}
    {R : Reader K C n m B} {v : T → K} {H : Checks I A J D}
    [Field F] [Fintype A] [Fintype D] [Fintype T]
    {M cap : ℕ} {a e μ : ℝ} {y : I → A → F}

/-- A collision estimate for one fixed parent, before any choice of
code coefficients. Only the finite set of passing labels is used. -/
def Limited (ok : A → Prop) (f : T → A → D) (cap : ℕ) (μ : ℝ) : Prop :=
  ∀ S : Finset A, S.card ≤ cap → (∀ a ∈ S, ok a) →
    (𝔼 t, ((Jet.conflict S (f t)).card : ℝ)) ≤ μ * S.card

omit [Fintype D] [Nonempty T] in
theorem Limited.mean {f : T → A → D} {ok : A → Prop} (h : Limited ok f cap μ)
    {x : A → F} (hx : ∀ a ∈ supp x, ok a) (hs : (supp x).card ≤ M)
    (hm : M ≤ cap) (hμ : 0 ≤ μ) :
    (𝔼 t, ((collisions (f t) x).card : ℝ)) ≤ μ * M := by
  refine le_trans ?_ ((h _ (hs.trans hm) hx).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hs) hμ))
  apply expect_le_expect
  intro t _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hz
  refine Jet.mem_conflict.mpr ⟨hu,?_⟩
  by_contra ha
  apply hn
  refine mem_filter.mpr ⟨hu,fun u hv heq => ?_⟩
  by_contra hne
  exact ha ⟨u,hv,Ne.symm hne,heq.symm⟩

omit [Fintype T] [Nonempty T] [Field K] in
theorem link_clean (hy : ∀ j, Shortening.dist (push (H.lhs j) (y (H.left j)))
    (push (H.rhs j) (y (H.right j))) ≤ e)
    {i k : I} {f g : A → D} (h : Link H i k f g) :
    Shortening.dist (push f (y i)) (push g (y k)) ≤ e := by
  obtain ⟨j,rfl,rfl,u,rfl,rfl⟩ := h
  rw [← push_comp,← push_comp]
  exact (shrink _ _ _).trans (hy j)

namespace SliceSpec
variable (S : SliceSpec R v H)

structure SparseSlices (S : SliceSpec R v H) (cap : ℕ) (μ : ℝ) : Prop where
  lines : ∀ i < n, ∀ x, Limited (H.allowed (S.ln i x)) (S.toPt i) cap μ
  planes : ∀ i < n, ∀ j < n, i ≠ j → ∀ x,
    Limited (H.allowed (S.pl i j x)) (S.toLn i j) cap μ

theorem budget {loss : ℝ} (h : Clean H y M loss e) (hm : M ≤ cap) (hμ : 0 ≤ μ)
    (hc : S.SparseSlices cap μ) :
    (S.grid y h.2.2.1).Budget (μ*M+e) e := by
  have hv := h.2.2.1
  have hd := h.2.2.2
  have hp (x : Cube T n) : Set.InjOn S.ptIn ↑(supp (y (S.pt x))) :=
    (S.pinj x).mono fun _ ha => hv _ _ ha
  have hl (i : ℕ) (hi : i < n) (x : Cube T n) :
      Set.InjOn S.lnIn ↑(supp (y (S.ln i x))) :=
    (S.linj i hi x).mono fun _ ha => hv _ _ ha
  have line (i : ℕ) (hi : i < n) (x : Cube T n) :=
    wire_loss (S.toPt i) (fun _ => S.ptIn) (y (S.ln i x))
      (fun t => y (S.pt (setCoord n i t x))) (fun _ => hp _) (e:=e) (fun t => by
        have h1 := S.lp i hi (setCoord n i t x)
        rw [S.stable,coord_set hi] at h1
        exact link_clean hd h1)
      (add_le_add ((hc.lines i hi x).mean (hv _) (h.1 _) hm hμ) (le_refl e))
  have plane (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (hn : i ≠ j) (x : Cube T n) :=
    wire_loss (S.toLn i j) (fun _ => S.lnIn) (y (S.pl i j x))
      (fun t => y (S.ln i (setCoord n j t x))) (fun _ => hl i hi _) (e:=e) (fun t => by
        have h1 := S.pln i hi j hj hn (setCoord n j t x)
        rw [S.fixed,coord_set hj] at h1
        exact link_clean hd h1)
      (add_le_add ((hc.planes i hi j hj hn x).mean (hv _) (h.1 _) hm hμ) (le_refl e))
  constructor
  · intro i hi x
    exact point_size (hp x) (link_clean hd (S.lp i hi x))
  · intro i hi x
    simp only [grid,allLines,mkLine,coord_set hi]
    exact (line i hi x).1
  · intro i hi x
    simp only [grid,allLines,mkLine,coord_set hi]
    exact (line i hi x).2
  · intro i hi j hj hn x
    simp only [grid,mkPlane,other,if_true,coord_set hj]
    exact (plane i hi j hj hn x).1
  · intro i hi j hj hn x
    simp only [grid,mkPlane,other,if_true,coord_set hj]
    exact (plane i hi j hj hn x).2

end SliceSpec
end Transport
#print axioms Transport.SliceSpec.budget
