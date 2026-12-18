import ShortBlock
open Finset WeightedTables Reconstruction TableCode
open scoped Classical BigOperators
noncomputable section
namespace Shortening

variable {F A B I J K V G : Type*} [Field F] [Field K] [AddCommGroup V] [AddCommGroup G]
variable {p d t M L : ℕ} {e μ u : ℝ} {C : Checks I A J B}
variable {X Y Z : Block K V G d t C} {f : V → V}

/-- A local map on each short table witnesses the claimed action
on long labels. The comparison may discard the padding positions. -/
def Sends (X Y : Block K V G d t C) (f : V → V) : Prop :=
  ∀ k, ∃ a b : A → A, Link C (X.index k) (Y.index k) a b ∧
    a ∘ X.view k = Y.view k ∘ f ∧ b ∘ Y.view k = Y.view k

def Tests (X : Block K V G d t C) (P : V → Prop) : Prop :=
  ∀ k, ∃ q ∈ C.predicates (X.index k), ∀ v, q (X.view k v) ↔ P v

inductive Route (X : Block K V G d t C) : Block K V G d t C → (V → V) → ℕ → Prop
  | start : Route X X id 0
  | next {Y Z f g n} : Route X Y f n → Sends Y Z g → Route X Z (g ∘ f) (n+1)
  | back {Y Z f n} : Route X Y f n → Sends Z Y id → Route X Z f (n+1)

variable [Fintype V] [Fintype A] [Fintype B] [Fintype K]

section
omit [AddCommGroup V]

theorem push_id (x : V → F) : push id x = x := by
  funext v
  unfold push
  rw [sum_eq_single v]
  · simp
  · intro y _ hy
    exact if_neg hy
  · simp

omit [Fintype A] in
theorem push_zero (a : V → A) : push a (0 : V → F) = 0 := by
  funext v
  simp [push]

theorem faults_dist (P : V → Prop) (x y : V → F) :
    ((faults x P).card : ℝ) ≤ (faults y P).card + dist x y := by
  have hs : faults x P ⊆ faults y P ∪ supp (x-y) := by
    intro a ha
    obtain ⟨hm,hp⟩ := mem_faults.mp ha
    by_cases h : x a = y a
    · exact mem_union.mpr (.inl (mem_faults.mpr ⟨mem_supp.mpr (h ▸ mem_supp.mp hm),hp⟩))
    · exact mem_union.mpr (.inr (mem_dif.mpr h))
  unfold dist Δ
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

def mask (x : V → F) (P : V → Prop) := keep (univ.filter (fun v => ¬P v)) x

theorem mask_support (x : V → F) (P : V → Prop) : supp (mask x P) = faults x P := by
  ext v
  rw [mem_faults,mem_supp,mem_supp]
  by_cases hv : P v <;> simp [mask,keep,hv,mem_filter]

theorem mask_push (a : V → A) (P : V → Prop) (Q : A → Prop) (h : ∀ v, Q (a v) ↔ P v)
    (x : V → F) : push a (mask x P) = mask (push a x) Q := by
  have he : univ.filter (fun v => ¬P v) =
      univ.filter (fun v => a v ∈ univ.filter (fun z => ¬Q z)) := by
    ext v
    simp [mem_filter,h]
  unfold mask
  rw [he,predicate_push]

end

variable {x : I → A → F} {W : Block K V G d t C → V → F}

/-- The short table and the projection of its parent differ by
at most 193u, including padding. -/
structure Recovered (x : I → A → F) (W : Block K V G d t C → V → F) (M : ℕ) (u μ : ℝ) : Prop where
  small : ∀ X, (supp (W X)).card ≤ M
  close : ∀ X k, dist (push (X.view k) (W X)) (x (X.index k)) ≤ 193*u
  sparse : ∀ X : Block K V G d t C, Sparse F X.view (2*M) μ

theorem transmit (hx : Local C x M e) (hw : Recovered x W M u μ)
    (hu : μ ≤ 1/10) (he : e ≤ u) (hs : Sends X Y f) :
    dist (push f (W X)) (W Y) ≤ 430*u := by
  have ht := sparse_control Y.view (hw.sparse Y)
    ((contraction f _).trans (hw.small X)) (hw.small Y)
  have hk (k : K) : dist (push (Y.view k) (push f (W X))) (push (Y.view k) (W Y)) ≤
      2 * (193*u) + e := by
    obtain ⟨a,b,h,ha,hb⟩ := hs k
    have hg := bridge a b (hw.close X k) (hw.close Y k) (h.bound hx)
    rw [push_comp,push_comp,ha,hb] at hg
    rw [push_comp]
    exact hg
  have hb := ht.trans (expect_le univ_nonempty (fun k _ => hk k))
  unfold dist
  linarith only [he,hb,mul_le_mul_of_nonneg_right hu
    (Nat.cast_nonneg (α:=ℝ) (Δ (push f (W X)) (W Y)))]

theorem validate (hx : Local C x M e) (hw : Recovered x W M u μ)
    (hu : μ ≤ 1/10) (he : e ≤ u) (hn : 0 ≤ u) {P : V → Prop} (hs : Tests X P) :
    ((faults (W X) P).card : ℝ) ≤ 216*u := by
  have hm : (supp (mask (W X) P)).card ≤ M := by
    rw [mask_support]
    exact (card_filter_le _ _).trans (hw.small X)
  have ht := sparse_control X.view (hw.sparse X) hm (y:=0) (by simp [supp])
  have hk (k : K) : (Δ (push (X.view k) (mask (W X) P))
      (push (X.view k) (0 : V → F)) : ℝ) ≤ e + 193*u := by
    obtain ⟨q,hq,hh⟩ := hs k
    rw [mask_push _ _ q hh,push_zero,Δ,sub_zero,mask_support]
    exact (faults_dist q _ _).trans (add_le_add (hx.valid _ _ hq) (hw.close X k))
  have hb := ht.trans (expect_le univ_nonempty (fun k _ => hk k))
  rw [Δ,sub_zero,mask_support] at hb
  linarith only [he,hb,hn,mul_le_mul_of_nonneg_right hu
    (Nat.cast_nonneg (α:=ℝ) (faults (W X) P).card)]

theorem along (hx : Local C x M e) (hw : Recovered x W M u μ)
    (hu : μ ≤ 1/10) (he : e ≤ u) {n : ℕ} (hs : Route X Y f n) :
    dist (push f (W X)) (W Y) ≤ n * (430*u) := by
  induction hs with
  | start => rw [push_id]; simp [dist,Δ,supp]
  | @next Y Z f g n _ hg ih =>
    rw [← push_comp,Nat.cast_succ,add_mul,one_mul]
    exact (tri _ _ _).trans (add_le_add ((shrink g _ _).trans ih) (transmit hx hw hu he hg))
  | @back Y Z f n _ hg ih =>
    have h := transmit hx hw hu he hg
    rw [push_id,symm] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (tri _ _ _).trans (add_le_add ih h)

theorem travel (hx : Local C x M e) (hw : Recovered x W M u μ)
    (hu : μ ≤ 1/10) (he : e ≤ u) (hn : 0 ≤ u) {n : ℕ} (hs : Route X Y f n) (hl : n ≤ L) :
    dist (push f (W X)) (W Y) ≤ L * (430*u) :=
  (along hx hw hu he hs).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity))

theorem source (hx : Local C x M e) (hw : Recovered x W M u μ)
    (hu : μ ≤ 1/10) (he : e ≤ u) (hn : 0 ≤ u) {n : ℕ} (hs : Route X Y f n) (hl : n ≤ L)
    (k : K) : size (x (Y.index k)) ≤ size (W X) + L * (430*u) + 193*u := by
  have h1 : size (push f (W X)) ≤ size (W X) := Nat.cast_le.mpr (contraction _ _)
  have h2 : size (push (Y.view k) (W Y)) ≤ size (W Y) := Nat.cast_le.mpr (contraction _ _)
  have h3 := sizes (W Y) (push f (W X))
  rw [symm] at h3
  have h4 := sizes (x (Y.index k)) (push (Y.view k) (W Y))
  rw [symm] at h4
  linarith only [h1,h2,h3,h4,travel hx hw hu he hn hs hl,hw.close Y k]

end Shortening

#print axioms Shortening.source
#print axioms Shortening.validate
#print axioms Shortening.transmit
