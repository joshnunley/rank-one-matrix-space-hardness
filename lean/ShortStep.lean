import ShortActions
open Finset WeightedTables Reconstruction TableCode
open scoped Classical
noncomputable section
namespace Shortening

variable {F A B I J K V G U R T : Type*} [Field F] [Field K] [AddCommGroup V] [AddCommGroup G]
variable {p d t M L cap : ℕ} {e μ u : ℝ} {C : Checks I A J B} {H : Checks U V R T}

def cost (L : ℕ) : ℝ := 1000 * (L+1)

/-- The wiring of a reduction round. No hypothesis about noisy inputs
or decoded outputs occurs in these conditions. -/
structure Layout (K G : Type*) [Field K] [AddCommGroup G] (d t L : ℕ)
    (C : Checks I A J B) (H : Checks U V R T) where
  base : U → Block K V G d t C
  covers : ∀ i : I, ∃ s Z f n k, n ≤ L ∧ Route (base s) Z f n ∧ Z.index k = i
  guards : ∀ s, ∀ P ∈ H.predicates s,
    ∃ Z n, n ≤ L ∧ Route (base s) Z id n ∧ Tests Z P
  comparisons : ∀ j, ∃ Z f g n m, ∃ out : V → T, n ≤ L ∧ m ≤ L ∧
    Route (base (H.left j)) Z f n ∧ Route (base (H.right j)) Z g m ∧
    out ∘ f = H.lhs j ∧ out ∘ g = H.rhs j

variable [Fintype V] [Fintype A] [Fintype B] [Fintype K] [Fintype T]

theorem assemble (D : Layout K G d t L C H) {x : I → A → F}
    {W : Block K V G d t C → V → F} (hx : Local C x M e) (hw : Recovered x W M u μ)
    (hu : μ ≤ 1/10) (he : e ≤ u) (hn : 0 ≤ u) (hbig : ∃ i, (M : ℝ) ≤ size (x i) + e) :
    Within F H M (cost L * u) := by
  have hpos : 0 ≤ (L:ℝ) * u := by positivity
  refine ⟨fun i => W (D.base i), fun i => hw.small _,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hbig
    obtain ⟨s,Z,f,n,k,hl,hr,rfl⟩ := D.covers i
    have hz := source hx hw hu he hn hr hl k
    refine ⟨s,?_⟩
    change (M:ℝ) ≤ size (W (D.base s)) + _
    unfold cost
    linarith only [hi,hz,he,hn,hpos]
  · intro s P hP
    obtain ⟨Z,n,hl,hr,ht⟩ := D.guards s P hP
    have hz := travel hx hw hu he hn hr hl
    rw [push_id] at hz
    change ((faults (W (D.base s)) P).card : ℝ) ≤ _
    refine le_trans (faults_dist P _ (W Z)) ?_
    unfold cost
    linarith only [hz,validate hx hw hu he hn ht,hpos,hn]
  · intro j
    obtain ⟨Z,f,g,n,m,out,hl,hl',hr,hr',hf,hg⟩ := D.comparisons j
    rw [← hf,← hg,← push_comp,← push_comp]
    have h1 := travel hx hw hu he hn hr hl
    have h2 := travel hx hw hu he hn hr' hl'
    rw [symm] at h2
    refine (shrink out _ _).trans ((tri _ (W Z) _).trans ?_)
    unfold cost
    linarith only [h1,h2,hpos,hn]

/-- A single interpolation width works at all three levels. -/
structure Room (K : Type*) [Fintype K] (p d t cap : ℕ) (μ : ℝ) : Prop where
  positive : 0 < t
  depth : t < d
  degree : d+t+t ≤ p
  small : μ ≤ 1/10
  width : ∃ l : ℕ, 0 < l ∧ l < p ∧ 2*cap * Fintype.card K < (l+1)^(d-t+1) ∧
    Jet.bound (d+t+t) (d+t) l < Fintype.card K ∧
    2 * (Jet.bound (d+t+t) (d+t) l : ℝ) ≤ μ * Fintype.card K

omit [Field K] in
theorem Room.budget (h : Room K p d t cap μ) (hm : M ≤ cap)
    {s : ℕ} (h1 : d-t ≤ s) (h2 : s ≤ d+t) : Polar.Budget K p s t (2*M) μ := by
  obtain ⟨l,_,hl,hc,hq,hr⟩ := h.width
  have hn : Jet.bound (s+t) s l ≤ Jet.bound (d+t+t) (d+t) l := by
    unfold Jet.bound
    gcongr
  have := h.degree
  have := h.depth
  have := h.positive
  refine ⟨by omega,by omega,by omega,l,hl,?_,hn.trans_lt hq,?_⟩
  · refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)) (hc.trans_le ?_)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)) hr

theorem Room.diagonal (h : Room K p d t cap μ) (M : ℕ) : (M:ℝ) / Fintype.card K ≤ μ*M := by
  obtain ⟨l,hl,_,_,_,hr⟩ := h.width
  have hn : 1 ≤ Jet.bound (d+t+t) (d+t) l := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) hl.ne')
  have hf : (1:ℝ) ≤ Jet.bound (d+t+t) (d+t) l := by exact_mod_cast hn
  have he : (1:ℝ) ≤ μ * Fintype.card K := by linarith
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) M)]

theorem restore [CharP K p] (D : Layout K G d t L C H) (h : Room K p d t cap μ)
    (hm : M ≤ cap) (hμ : 0 ≤ μ) (he : 0 ≤ e) (hx : Within F C M e) :
    Within F H M (cost L * (e+μ*M)) := by
  obtain ⟨x,hsmall,hlarge,hvalid,hcomp⟩ := hx
  have hx' : Local C x M e := ⟨hsmall,hvalid,hcomp⟩
  have ha := h.budget hm (s:=d+t) (by omega) le_rfl
  have hb := h.budget hm (s:=d) (by omega) (by omega)
  have hc := h.budget hm (s:=d-t) le_rfl (by omega)
  have hz (X : Block K V G d t C) :=
    X.recover h.depth h.degree hb hc hμ h.small (h.diagonal M) he hx'
  choose W hs hd using hz
  have hw : Recovered x W M (e+μ*M) μ := ⟨hs,hd,fun X => X.sparse ha⟩
  exact assemble D hx' hw h.small (le_add_of_nonneg_right (by positivity)) (by positivity) hlarge

end Shortening

namespace Shortening
open TableCode
/-- Different rounds may have different dimensions and coordinate
systems. Only the length bound, list cap and error rate are shared. -/
def Wired {I A J B U V R T : Type} (C : Checks I A J B) (H : Checks U V R T)
    (L cap : ℕ) (μ : ℝ) : Prop :=
  ∃ (K G : Type) (_kf : Field K) (_fin : Fintype K) (_gg : AddCommGroup G)
    (_vv : AddCommGroup V) (p d t : ℕ) (_ : CharP K p),
    Room K p d t cap μ ∧ Nonempty (Layout K G d t L C H)

variable {Is As Js Bs : ℕ → Type} [∀ j, Fintype (As j)] [∀ j, Fintype (Bs j)]
  (H : ∀ j, Checks (Is j) (As j) (Js j) (Bs j))

theorem step (F : Type*) [Field F] {r L cap : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hw : ∀ j < r, Wired (H j) (H (j+1)) L cap μ) :
    Step H F r cap (cost L) μ := by
  intro j hj M _ hm z hz hx
  obtain ⟨K,G,hk,hf,hg,hv,p,d,t,hp,hr,⟨D⟩⟩ := hw j hj
  exact restore D hr hm hμ hz hx

end Shortening

#print axioms Shortening.step
#print axioms Shortening.restore
