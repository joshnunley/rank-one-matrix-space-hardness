import PolarCover
open Polynomial Finset WeightedTables Reconstruction
open scoped Classical BigOperators
noncomputable section
namespace Polar

variable {K V G A B : Type*} [Field K] [Fintype K]
variable {d t p l M : ℕ} {μ : ℝ}

structure Budget (K : Type*) [Fintype K] (p d t M : ℕ) (μ : ℝ) : Prop where
  pos : 0 < d
  deg : d+t ≤ p
  short : d < p
  room : ∃ l : ℕ, l < p ∧ M * Fintype.card K < (l+1)^(d+1) ∧
    Jet.bound (d+t) d l < Fintype.card K ∧
    2 * (Jet.bound (d+t) d l : ℝ) ≤ μ * Fintype.card K

/-- Select a tag and then a polynomial. Since a collision preserves
the tag, only the distinct polynomials in this tag class matter. -/
theorem cut_peel [CharP K p] (hb : Budget K p d t M μ)
    (hl : l < p) (hc : M * Fintype.card K < (l+1)^(d+1))
    (hn : Jet.bound (d+t) d l < Fintype.card K)
    (e : A → G × K[X]) (hi : Function.Injective e) (φ : K → A → B)
    (hφ : ∀ a x y, φ a x = φ a y → cut d t a (e x) = cut d t a (e y))
    {S : Finset A} (hs : S.Nonempty) (hm : S.card ≤ M)
    (hd : ∀ x ∈ S, (e x).2.natDegree < d+t) :
    ∃ x ∈ S, (Jet.exceptions φ S x).card ≤ Jet.bound (d+t) d l := by
  obtain ⟨z,hz⟩ := hs
  let U := S.filter (fun x => (e x).1 = (e z).1)
  let P := U.image (fun x => (e x).2)
  have hu : U.Nonempty := ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  have hp : P.card ≤ M := card_image_le.trans ((card_filter_le _ _).trans hm)
  have hg : ∀ f ∈ P, f.natDegree < d+t := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact hd x (mem_filter.mp hx).1
  obtain ⟨f,hf,hbad⟩ := Jet.sparse_label hb.deg hb.short hl (hu.image _) hg
    ((Nat.mul_le_mul_right _ hp).trans_lt hc) hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  obtain ⟨hxs,hxt⟩ := mem_filter.mp hx
  refine ⟨x,hxs,le_trans (card_le_card ?_) hbad⟩
  intro a ha
  obtain ⟨y,hy,hne,he⟩ := Jet.mem_exceptions.mp ha
  have ht := congrArg Prod.fst (hφ a x y he)
  change (e x).1 = (e y).1 at ht
  have hu' : y ∈ U := mem_filter.mpr ⟨hy,ht.symm.trans hxt⟩
  have hj := Jet.trim_jet hb.pos hb.deg (hd x hxs) (hd y hy) a
    (congrArg Prod.snd (hφ a x y he))
  apply mem_filter.mpr
  exact ⟨mem_univ _,(e y).2,mem_image_of_mem _ hu',
    fun heq => hne (hi (Prod.ext ht heq)),hj⟩

def loss [DecidableEq B] (S : Finset A) (f : A → B) := S.card - (S.image f).card

theorem cut_loss [CharP K p] [DecidableEq B] (hb : Budget K p d t M μ)
    (e : A → G × K[X]) (hi : Function.Injective e) (φ : K → A → B)
    (hφ : ∀ a x y, φ a x = φ a y → cut d t a (e x) = cut d t a (e y))
    {S : Finset A} (hm : S.card ≤ M) (hd : ∀ x ∈ S, (e x).2.natDegree < d+t) :
    2 * (𝔼 a, (loss S (φ a) : ℝ)) ≤ μ * S.card := by
  obtain ⟨l,hl,hc,hn,hr⟩ := hb.room
  have hx : ∑ a, loss S (φ a) ≤ S.card * Jet.bound (d+t) d l := by
    apply Jet.peel
    intro U hu hne
    exact cut_peel hb hl hc hn e hi φ hφ hne ((card_le_card hu).trans hm)
      (fun x h => hd x (hu h))
  have hy := Nat.cast_le (α:=ℝ) |>.mpr hx
  rw [Nat.cast_sum,Nat.cast_mul] at hy
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  nlinarith only [hy,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) S.card)]

variable {F : Type*} [Field F] [Fintype A]

theorem collisions_bound {T : Type*} [DecidableEq T] (x : A → F) (f : A → B) (g : A → T)
    (hg : ∀ a b, f a = f b → g a = g b) :
    ((collisions f x).card : ℝ) ≤ 2 * (loss (supp x) g : ℝ) := by
  have hs : collisions f x ⊆ Jet.conflict (supp x) g := by
    intro a ha
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
    apply Jet.mem_conflict.mpr
    refine ⟨hm,?_⟩
    by_contra he
    apply hn
    refine mem_filter.mpr ⟨hm,?_⟩
    intro b hb heq
    by_contra hne
    exact he ⟨b,hb,Ne.symm hne,hg a b heq.symm⟩
  have h := (card_le_card hs).trans (Jet.twice (supp x) g)
  unfold loss
  exact_mod_cast h

theorem cut_sparse [CharP K p] (hb : Budget K p d t M μ)
    (e : A → G × K[X]) (hi : Function.Injective e) (φ : K → A → B)
    (hφ : ∀ a x y, φ a x = φ a y → cut d t a (e x) = cut d t a (e y))
    (hd : ∀ x, (e x).2.natDegree < d+t) : Sparse F φ M μ := by
  intro x hx
  have he := cut_loss hb e hi φ hφ hx (fun x _ => hd x)
  refine le_trans (expect_le_expect (fun a _ => collisions_bound x (φ a) (φ a)
    (fun _ _ h => h))) ?_
  rw [← mul_expect]
  exact he

omit [Fintype A] in
theorem loss_comp {T U : Type*} [DecidableEq T] [DecidableEq U]
    (S : Finset A) (f : A → T) (g : T → U) :
    (loss S (g ∘ f) : ℝ) = (loss S f : ℝ) + (loss (S.image f) g : ℝ) := by
  have h1 : (S.image f).card ≤ S.card := card_image_le
  have h2 : ((S.image f).image g).card ≤ (S.image f).card := card_image_le
  unfold loss
  rw [← image_image,← Nat.cast_add]
  congr 1
  omega

/-- Successive restrictions charge the deficit on the distinct
intermediate images, including any tags. -/
theorem two_sparse [CharP K p] (hb : Budget K p d t M μ)
    (hc : Budget K p (d-t) t M μ) (hμ : 0 ≤ μ)
    (e : A → G × K[X]) (hi : Function.Injective e)
    (φ : K → K → A → B)
    (hφ : ∀ i j x y, φ i j x = φ i j y →
      Family.two d t i j (e x) = Family.two d t i j (e y))
    (hd : ∀ x, (e x).2.natDegree < d+t)
    (x : A → F) (hm : (supp x).card ≤ M) :
    (𝔼 i, 𝔼 j, ((collisions (φ i j) x).card : ℝ)) ≤ 2 * (μ * (supp x).card) := by
  let f := fun i => cut d t i ∘ e
  let g := cut (d-t) t (K:=K) (G:=G)
  let S := supp x
  have h1 := cut_loss hb e hi f (fun _ _ _ h => h) hm (fun z _ => hd z)
  have h2 (i : K) : 2 * (𝔼 j, (loss (S.image (f i)) (g j) : ℝ)) ≤ μ * S.card := by
    have hcard : (S.image (f i)).card ≤ S.card := card_image_le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hμ)
    apply cut_loss hc id Function.injective_id g (fun _ _ _ h => h) (hcard.trans hm)
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact (Jet.trim_deg hb.pos i (hd z)).trans_le (by omega)
  have h3 (i : K) : (𝔼 j, ((collisions (φ i j) x).card : ℝ)) ≤
      2 * (loss S (f i) : ℝ) + μ * S.card := by
    have ht := expect_le_expect (s:=univ) fun j _ =>
      collisions_bound x (φ i j) (g j ∘ f i) (hφ i j)
    simp_rw [loss_comp] at ht
    rw [← mul_expect,expect_add_distrib,Fintype.expect_const,mul_add] at ht
    exact ht.trans (add_le_add le_rfl (h2 i))
  refine le_trans (expect_le_expect (fun i _ => h3 i)) ?_
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,two_mul (μ * _)]
  exact add_le_add h1 le_rfl

namespace Family
variable [AddCommGroup V] [AddCommGroup G] [Fintype V] [CharP K p]
variable (R : Family K V G d t)

omit [Fintype V] [Fintype K] [CharP K p] in
theorem short (hd : 0 < d) (k : K) (x : R.Label k) : x.val.2.natDegree < d+t := by
  obtain ⟨v,rfl⟩ := R.onto x
  exact Jet.trim_deg (by omega) k (R.small v)

theorem global_sparse (ha : Budget K p (d+t) t M μ) :
    Sparse F (fun k v => (R.see k v).val) M μ := by
  apply cut_sparse ha (fun v => (R.tag v,R.enc v)) ?_ _ (fun _ _ _ h => h) R.small
  intro x y h
  exact R.inj (congrArg Prod.snd h)

theorem overlap_sparse (hp : d+t+t ≤ p) (hb : Budget K p d t M μ) (k : K) :
    Sparse F (R.pair k) M μ :=
  cut_sparse hb Subtype.val Subtype.val_injective _ (fun i _ _ => R.pair_cut hb.pos hp k i)
    (R.short hb.pos k)

theorem triple_mean (ht : t < d) (hp : d+t+t ≤ p)
    (hb : Budget K p d t (2*M) μ) (hc : Budget K p (d-t) t (2*M) μ)
    (hμ : 0 ≤ μ) (H : ∀ k, R.Label k → F) (hm : ∀ k, (supp (H k)).card ≤ M) :
    (𝔼 i, 𝔼 j, 𝔼 k, (tripleLoss (R.cover ht hp) H i j k : ℝ)) ≤ 4 * (μ * M) := by
  have hx (k : K) : (𝔼 i, 𝔼 j, (tripleLoss (R.cover ht hp) H i j k : ℝ)) ≤
      4 * (μ * M) := by
    have h := two_sparse hb hc hμ (fun x : R.Label k => x.val) Subtype.val_injective
      (R.triple k) (fun i j _ _ => R.triple_cut k i j) (R.short hb.pos k) (H k)
      ((hm k).trans (by omega))
    have he (i j : K) : (tripleLoss (R.cover ht hp) H i j k : ℝ) ≤
        ((collisions (R.triple k i j) (H k)).card : ℝ) := by
      unfold tripleLoss
      split
      · exact le_rfl
      · simp
    refine le_trans (expect_le_expect (fun i _ => expect_le_expect (fun j _ => he i j)))
      (h.trans ?_)
    have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (hm k)) hμ
    linarith only [h1,mul_nonneg hμ (Nat.cast_nonneg (α:=ℝ) M)]
  have he := expect_le univ_nonempty (fun k _ => hx k)
  rw [expect_comm] at he
  refine le_trans ?_ he
  apply expect_le_expect
  intro i _
  rw [expect_comm]

/-- Direct polynomial version of weighted reconstruction. No average
collision estimates or abstract gluing laws are assumed. -/
theorem recover (ht : t < d) (hp : d+t+t ≤ p)
    (hb : Budget K p d t (2*M) μ) (hc : Budget K p (d-t) t (2*M) μ)
    (hμ : 0 ≤ μ) (hu : μ ≤ 1/10) (hq : (M : ℝ) / Fintype.card K ≤ μ*M)
    (H : ∀ k, R.Label k → F) (hm : ∀ k, (supp (H k)).card ≤ M)
    {e : ℝ} (he : ∀ i j, (Δ (push (R.pair i j) (H i)) (push (R.pair j i) (H j)) : ℝ) ≤ e) :
    ∃ P : V → F, (supp P).card ≤ M ∧
      ∀ k, (Δ (push (R.see k) P) (H k) : ℝ) ≤ 64 * (μ*M+e) :=
  reconstruct (R.cover ht hp) H hμ hu hq (R.overlap_sparse hp hb)
    (R.triple_mean ht hp hb hc hμ H hm) he hm

end Family
end Polar

#print axioms Polar.Family.recover
#print axioms Polar.Family.global_sparse
