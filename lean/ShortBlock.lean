import PolarCounts
import TableCode
open Finset WeightedTables Reconstruction TableCode
open scoped Classical BigOperators
noncomputable section
namespace Shortening

variable {F A B T : Type*} [Field F] [Fintype A] [Fintype B] [Fintype T]

def dist (x y : A → F) : ℝ := Δ x y
def size (x : A → F) : ℝ := (supp x).card
def faults (x : A → F) (P : A → Prop) := (supp x).filter (fun a => ¬P a)

theorem mem_faults {x : A → F} {P : A → Prop} {a : A} :
    a ∈ faults x P ↔ a ∈ supp x ∧ ¬P a := mem_filter

theorem symm (x y : A → F) : dist x y = dist y x := by
  have he : supp (x-y) = supp (y-x) := by ext; rw [mem_dif,mem_dif,ne_comm]
  rw [dist,dist,Δ,Δ,he]

theorem tri (x y z : A → F) : dist x z ≤ dist x y + dist y z := by
  unfold dist
  exact_mod_cast triangle x y z

theorem sizes (x y : A → F) : size x ≤ size y + dist x y := by
  unfold size dist
  exact_mod_cast size_le x y

theorem shrink (f : A → B) (x y : A → F) : dist (push f x) (push f y) ≤ dist x y :=
  Nat.cast_le.mpr (distance_contraction _ _ _)

theorem bridge {x y : A → F} {u v : B → F} {g e : ℝ} (f : A → T) (h : B → T)
    (hx : dist x y ≤ g) (hu : dist u v ≤ g) (he : dist (push f y) (push h v) ≤ e) :
    dist (push f x) (push h u) ≤ 2*g + e := by
  have hv := (shrink h v u).trans ((symm v u).le.trans hu)
  linarith only [tri (push f x) (push f y) (push h u),tri (push f y) (push h v) (push h u),
    (shrink f x y).trans hx,hv,he]

theorem restrict_size (f : A ↪ B) (x : B → F) :
    (supp (x ∘ f)).card ≤ (supp x).card :=
  card_le_card_of_injOn f (fun _ ha => mem_supp.mpr ((mem_supp (x:=x ∘ f)).mp ha)) f.injective.injOn

theorem padding_error (f : A ↪ B) (x : B → F) :
    dist (push f (x ∘ f)) x ≤ (faults x (fun b => b ∈ Set.range f)).card := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  have h := mem_dif.mp hb
  have hn : b ∉ Set.range f := by
    rintro ⟨a,rfl⟩
    apply h
    unfold push
    rw [sum_eq_single a]
    · simp
    · intro t _ ht
      rw [if_neg (f.injective.ne ht)]
    · simp
  have hz : push f (x ∘ f) b = 0 :=
    sum_eq_zero fun a _ => if_neg (fun he => hn ⟨a,he⟩)
  exact mem_faults.mpr ⟨mem_supp.mpr (fun he => h (hz.trans he.symm)),hn⟩

variable {K V G I J : Type*} [Field K] [AddCommGroup V] [AddCommGroup G]
variable {p d t M : ℕ} {e μ : ℝ}

structure Local (C : Checks I A J B) (x : I → A → F) (M : ℕ) (e : ℝ) : Prop where
  small : ∀ i, (supp (x i)).card ≤ M
  valid : ∀ i, ∀ P ∈ C.predicates i, ((faults (x i) P).card : ℝ) ≤ e
  equal : ∀ j, dist (push (C.lhs j) (x (C.left j))) (push (C.rhs j) (x (C.right j))) ≤ e

/-- An actual comparison, possibly followed by a common decoding
map on its two outputs. -/
def Link (C : Checks I A J B) (u v : I) (f g : A → T) : Prop :=
  ∃ j, C.left j = u ∧ C.right j = v ∧ ∃ h : B → T, h ∘ C.lhs j = f ∧ h ∘ C.rhs j = g

variable {C : Checks I A J B} {x : I → A → F}

theorem Link.bound (hx : Local C x M e) {u v : I} {f g : A → T} (h : Link C u v f g) :
    dist (push f (x u)) (push g (x v)) ≤ e := by
  obtain ⟨j,rfl,rfl,h,rfl,rfl⟩ := h
  rw [← push_comp,← push_comp]
  exact (shrink _ _ _).trans (hx.equal j)

/-- One family in the short system. Each pair is compared on its
overlap, and a padding test removes labels outside the embedding. -/
structure Block (K V G : Type*) [Field K] [AddCommGroup V] [AddCommGroup G]
    (d t : ℕ) (C : Checks I A J B) where
  R : Polar.Family K V G d t
  index : K → I
  pad : ∀ i, R.Label i ↪ A
  valid : ∀ i, (fun a => a ∈ Set.range (pad i)) ∈ C.predicates (index i)
  compare : ∀ i j, i ≠ j → ∃ f g : A → Set V,
    Link C (index i) (index j) f g ∧ f ∘ pad i = R.pair i j ∧ g ∘ pad j = R.pair j i

namespace Block
variable (Z : Block K V G d t C)
def view (i : K) := Z.pad i ∘ Z.R.see i
def clean (x : I → A → F) (i : K) := x (Z.index i) ∘ Z.pad i

variable [Fintype V]

theorem pad_bound (hx : Local C x M e) (i : K) :
    dist (push (Z.pad i) (Z.clean x i)) (x (Z.index i)) ≤ e :=
  (padding_error _ _).trans (hx.valid _ _ (Z.valid i))

theorem pair_bound (he : 0 ≤ e) (hx : Local C x M e) (i j : K) :
    dist (push (Z.R.pair i j) (Z.clean x i)) (push (Z.R.pair j i) (Z.clean x j)) ≤ 3*e := by
  by_cases hij : i = j
  · subst j
    simp [dist,Δ,supp,he]
  obtain ⟨f,g,h,hi,hj⟩ := Z.compare i j hij
  have ht := bridge f g (Z.pad_bound hx i) (Z.pad_bound hx j) (h.bound hx)
  rw [push_comp,push_comp,hi,hj] at ht
  linarith

variable [Fintype K] [CharP K p]

omit [Fintype A] [Fintype B] in
theorem sparse (ha : Polar.Budget K p (d+t) t M μ) :
    Sparse F Z.view M μ := by
  apply Polar.cut_sparse ha (fun v => (Z.R.tag v,Z.R.enc v)) ?_ _ ?_ Z.R.small
  · intro x y h
    exact Z.R.inj (congrArg Prod.snd h)
  · intro i x y he
    exact congrArg Subtype.val ((Z.pad i).injective he)

/-- One common error allowance includes invalid padding at the
observed short table itself. -/
theorem recover (ht : t < d) (hp : d+t+t ≤ p)
    (hb : Polar.Budget K p d t (2*M) μ) (hc : Polar.Budget K p (d-t) t (2*M) μ)
    (hμ : 0 ≤ μ) (hu : μ ≤ 1/10) (hq : (M : ℝ) / Fintype.card K ≤ μ*M)
    (he : 0 ≤ e) (hx : Local C x M e) :
    ∃ P : V → F, (supp P).card ≤ M ∧
      ∀ k, dist (push (Z.view k) P) (x (Z.index k)) ≤ 193 * (e + μ*M) := by
  obtain ⟨P,hP,hk⟩ := Z.R.recover ht hp hb hc hμ hu hq (Z.clean x)
    (fun k => (restrict_size _ _).trans (hx.small _)) (Z.pair_bound he hx)
  refine ⟨P,hP,?_⟩
  intro k
  unfold view
  rw [← push_comp]
  have hg := (shrink (Z.pad k) _ _).trans (show dist _ _ ≤ _ from hk k)
  refine le_trans (tri _ _ _) ((add_le_add hg (Z.pad_bound hx k)).trans ?_)
  linarith only [mul_nonneg hμ (Nat.cast_nonneg (α:=ℝ) M)]

end Block
end Shortening

#print axioms Shortening.Block.recover
#print axioms Shortening.Block.sparse
