import WeightedTables
import RankExponent

/-!
The final constraint tables of Hair & Sahai, §§6.2 and 8.1. This file
constructs the code on any such finite system. All properties of the
PCP that are used in the final implication are explicit hypotheses.
-/
noncomputable section
open scoped Classical
open Finset DistanceRank WeightedTables Filter
namespace TableCode

/-- The alphabet may be padded to a common size and forbidden labels
set to zero. The answer types may be padded by injections as well. -/
structure Checks (I A J B : Type*) where
  predicates : I → Set (A → Prop)
  left : J → I
  right : J → I
  lhs : J → A → B
  rhs : J → A → B

variable {F I A J B : Type*} [Field F] {n : ℕ}

def Checks.allowed (H : Checks I A J B) (i : I) (a : A) :=
  ∀ p ∈ H.predicates i, p a

def Consistent (H : Checks I A J B) (s : I → A) : Prop :=
  (∀ i, H.allowed i (s i)) ∧
  (∀ j, H.lhs j (s (H.left j)) = H.rhs j (s (H.right j)))

variable [Fintype A]

theorem push_add (f : A → B) (x y : A → F) :
    push f (x+y) = push f x + push f y := by
  funext b
  simp only [push, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

theorem push_smul (f : A → B) (x : A → F) (c : F) :
    push f (c • x) = c • push f x := by
  funext b
  simp only [push, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

def Valid (H : Checks I A J B) (x : I → A → F) : Prop :=
  (∀ i a, ¬ H.allowed i a → x i a = 0) ∧
  (∀ j, push (H.lhs j) (x (H.left j)) = push (H.rhs j) (x (H.right j)))

def unpack (e : I × A ≃ Fin n) (v : Word F n) (i : I) (a : A) :=
  v (e (i,a))

def code (F : Type*) [Field F] (e : I × A ≃ Fin n) (H : Checks I A J B) :
    Submodule F (Word F n) where
  carrier := {v | Valid H (unpack e v)}
  zero_mem' := by
    constructor
    · exact fun _ _ _ => rfl
    · intro j
      funext b
      simp [push, unpack]
  add_mem' := by
    intro v w hv hw
    constructor
    · intro i a ha
      change unpack e v i a + unpack e w i a = 0
      rw [hv.1 i a ha, hw.1 i a ha, add_zero]
    · intro j
      change push _ (unpack e v _ + unpack e w _) =
        push _ (unpack e v _ + unpack e w _)
      rw [push_add, push_add, hv.2 j, hw.2 j]
  smul_mem' := by
    intro c v hv
    constructor
    · intro i a ha
      change c * unpack e v i a = 0
      rw [hv.1 i a ha, mul_zero]
    · intro j
      change push _ (c • unpack e v _) = push _ (c • unpack e v _)
      rw [push_smul, push_smul, hv.2 j]

def indicator (F : Type*) [Field F] (s : I → A) (e : I × A ≃ Fin n) : Word F n :=
  fun z => if (e.symm z).2 = s (e.symm z).1 then 1 else 0

omit [Fintype A] in
theorem selected (F : Type*) [Field F] (s : I → A) (e : I × A ≃ Fin n) (i : I) (a : A) :
    unpack e (indicator F s e) i a = if a = s i then 1 else 0 := by
  simp [unpack, indicator]

theorem push_selected (F : Type*) [Field F] (f : A → B) (s : I → A)
    (e : I × A ≃ Fin n) (i : I) (b : B) :
    push f (unpack e (indicator F s e) i) b = if f (s i) = b then 1 else 0 := by
  unfold push
  rw [sum_eq_single (s i)]
  · simp [selected]
  · intro a _ h
    simp [selected, h]
  · simp

theorem indicator_mem (F : Type*) [Field F] {s : I → A} (e : I × A ≃ Fin n)
    {H : Checks I A J B} (hs : Consistent H s) :
    indicator F s e ∈ code F e H := by
  constructor
  · intro i a h
    rw [selected, if_neg (show a ≠ s i from fun he => h (he.symm ▸ hs.1 i))]
  · intro j
    funext b
    rw [push_selected, push_selected, hs.2]

omit [Fintype A] in
theorem indicator_wt [Fintype I] (F : Type*) [Field F] (s : I → A) (e : I × A ≃ Fin n) :
    wt (indicator F s e) = Fintype.card I := by
  let g := fun i => e (i,s i)
  have hi : Function.Injective g := fun _ _ he => congrArg Prod.fst (e.injective he)
  have he : supp (indicator F s e) = univ.image g := by
    ext z
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective z
    rw [mem_supp, mem_image]
    simp [indicator,g, eq_comm]
  change (supp (indicator F s e)).card = _
  rw [he, card_image_of_injective _ hi, card_univ]

theorem local_weight (e : I × A ≃ Fin n) (v : Word F n) (i : I) :
    (supp (unpack e v i)).card ≤ wt v := by
  change _ ≤ (supp v).card
  refine card_le_card_of_injOn (fun a => e (i,a)) ?_ ?_
  · intro a ha
    have h : unpack e v i a ≠ 0 := mem_supp.mp ha
    exact mem_supp.mpr h
  · intro a _ b _ hab
    exact congrArg Prod.snd (e.injective hab)

/-- Error at most z on each predicate and comparison. The loss of
the largest list is also at most z, relative to the original M. -/
def Within (F : Type*) [Field F] [Fintype B] (H : Checks I A J B) (M : ℕ) (z : ℝ) : Prop :=
  ∃ x : I → A → F,
    (∀ i, (supp (x i)).card ≤ M) ∧
    (∃ i, (M : ℝ) ≤ (supp (x i)).card + z) ∧
    (∀ i, ∀ p ∈ H.predicates i, (((supp (x i)).filter (fun a => ¬ p a)).card : ℝ) ≤ z) ∧
    (∀ j, (Δ (push (H.lhs j) (x (H.left j)))
      (push (H.rhs j) (x (H.right j))) : ℝ) ≤ z)

theorem within_mono [Fintype B] (H : Checks I A J B) {M : ℕ} {z z' : ℝ}
    (h : Within F H M z) (he : z ≤ z') : Within F H M z' := by
  obtain ⟨x,h1,⟨i,h2⟩,h3,h4⟩ := h
  exact ⟨x,h1,⟨i,h2.trans (by gcongr)⟩,fun j p hp => (h3 j p hp).trans he, fun j => (h4 j).trans he⟩

theorem from_word [Fintype B] [Fintype I] [Nonempty I] (e : I × A ≃ Fin n)
    (H : Checks I A J B) (v : Word F n) (hc : v ∈ code F e H) (hv : v ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ M ≤ wt v ∧ Within F H M 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ
    (fun j => (supp (unpack e v j)).card) univ_nonempty
  refine ⟨_, ?_, local_weight e v i, unpack e v, fun j => hi j (mem_univ _),
    ⟨i, by simp⟩, ?_, ?_⟩
  · obtain ⟨z,hz⟩ := Function.ne_iff.mp hv
    obtain ⟨⟨j,a⟩, rfl⟩ := e.surjective z
    have ha : a ∈ supp (unpack e v j) := mem_supp.mpr hz
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨a,ha⟩) (hi j (mem_univ _))
  · intro j p hp
    have he : (supp (unpack e v j)).filter (fun a => ¬ p a) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      exact mem_supp.mp h1 (hc.1 _ _ (fun ha' => h2 (ha' p hp)))
    simp [he]
  · intro j
    rw [hc.2 j]
    simp [Δ, supp]

theorem one_word [Fintype I] [Nonempty I] (F : Type*) [Field F] (e : I × A ≃ Fin n)
    (H : Checks I A J B) (hs : ∃ s, Consistent H s) :
    ∃ v ∈ code F e H, v ≠ 0 ∧ wt v ≤ Fintype.card I := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨indicator F s e, indicator_mem F e hs, ?_, (indicator_wt F s e).le⟩
  intro he
  let i := Classical.arbitrary I
  have h1 := selected F s e i (s i)
  simp [he,unpack] at h1

section Sequence

variable {I' A' J' B' : ℕ → Type*} [∀ j, Fintype (I' j)] [∀ j, Fintype (A' j)]
  [∀ j, Fintype (B' j)] [Nonempty (I' 0)]
  (H : ∀ j, Checks (I' j) (A' j) (J' j) (B' j))

/-- The backward step needed from §5.1, stated at the level
of finite tables. C includes the dimension-dependent growth. -/
def Step (F : Type*) [Field F] (rounds cap : ℕ) (C μ : ℝ) : Prop :=
  ∀ j < rounds, ∀ M : ℕ, 0 < M → M ≤ cap → ∀ z : ℝ, 0 ≤ z →
    Within F (H j) M z → Within F (H (j+1)) M (C * (z + μ * M))

omit [∀ j, Fintype (I' j)] [Nonempty (I' 0)] in
theorem iterate {rounds cap M : ℕ} {C μ : ℝ} (hC : 1 ≤ C) (hμ : 0 ≤ μ)
    (hstep : Step H F rounds cap C μ) (hM : 0 < M) (hm : M ≤ cap)
    (h0 : Within F (H 0) M 0) :
    ∀ j ≤ rounds, Within F (H j) M (μ * (2*C)^j * M) := by
  intro j
  induction j with
  | zero =>
    intro _
    apply within_mono _ h0
    positivity
  | succ j ih =>
    intro hj
    have hp : 0 ≤ C := by linarith
    have hx := hstep j hj M hM hm _ (by positivity) (ih (by omega))
    refine within_mono _ hx ?_
    have he : 1 ≤ (2*C)^j := one_le_pow₀ (by linarith)
    rw [pow_succ]
    nlinarith only [mul_nonneg (show 0 ≤ C*μ*(M : ℝ) by positivity) (sub_nonneg.mpr he)]

/-- A conditional version of the §8.1 distance conclusion. P may be
satisfiability of an input formula. The predicates Step and decode
are proof obligations, not instances or imported axioms. -/
theorem distance_from_tables (F : Type*) [Field F]
    (e : I' 0 × A' 0 ≃ Fin n) (P : Prop)
    {rounds cap : ℕ} {C μ β G : ℝ}
    (hC : 1 ≤ C) (hμ : 0 ≤ μ) (hsmall : μ * (2*C)^rounds ≤ β)
    (hcap : (Fintype.card (I' 0) : ℝ) * G ≤ cap)
    (forward : P → ∃ s, Consistent (H 0) s)
    (backward : Step H F rounds cap C μ)
    (decode : ∀ M : ℕ, 0 < M → M ≤ cap →
      Within F (H rounds) M (β * M) → P) :
    (P → ∃ v ∈ code F e (H 0), v ≠ 0 ∧ wt v ≤ Fintype.card (I' 0)) ∧
    (¬ P → ∀ v ∈ code F e (H 0), v ≠ 0 →
      (Fintype.card (I' 0) : ℝ) * G < (wt v : ℝ)) := by
  refine ⟨fun hp => one_word F e _ (forward hp), ?_⟩
  intro hno v hv hne
  by_contra! hlow
  obtain ⟨M,hM,hw,h0⟩ := from_word e _ v hv hne
  have hmc : M ≤ cap := by
    have hw' : wt v ≤ cap := by exact_mod_cast hlow.trans hcap
    exact hw.trans hw'
  apply hno
  apply decode M hM hmc
  exact within_mono _ (iterate H hC hμ backward hM hmc h0 rounds le_rfl)
    (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg M))

end Sequence

/-- A size threshold uniform in the systems and their parameters.
The matrix space depends on the code and the number of tables only.
Taking P to be satisfiability still requires constructing H, proving
the four source obligations, and proving polynomial running time. -/
theorem rank_from_tables (F : Type*) [Field F] [Finite F]
    {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∀ᶠ m : ℕ in atTop,
      ∀ {Is As Js Bs : ℕ → Type} [∀ j, Fintype (Is j)] [∀ j, Fintype (As j)]
        [∀ j, Fintype (Bs j)] [Nonempty (Is 0)]
        (H : ∀ j, Checks (Is j) (As j) (Js j) (Bs j))
        (e : Is 0 × As 0 ≃ Fin m),
      ∃ L : Submodule F (Square F m),
      Transfers (code F e (H 0)) (Fintype.card (Is 0))
        (Nat.clog (Nat.card F) (m*m+1)) L ∧
      ∀ (P : Prop) (rounds cap : ℕ) (C μ β : ℝ),
        1 ≤ C → 0 ≤ μ → μ * (2*C)^rounds ≤ β →
        (Fintype.card (Is 0) : ℝ) * (m : ℝ)^(1-ε/2) ≤ cap →
        (P → ∃ s, Consistent (H 0) s) →
        Step H F rounds cap C μ →
        (∀ M : ℕ, 0 < M → M ≤ cap → Within F (H rounds) M (β * M) → P) →
        (P → ∃ X ∈ L, X.rank = 1) ∧
        (¬ P → ∀ X ∈ L, X ≠ 0 → (m : ℝ)^(1-ε) < (X.rank : ℝ)) := by
  filter_upwards [asymptotic_transfer F he hu] with m hm
  intro Is As Js Bs ii aa bb hh H e
  obtain ⟨L,hL,hy,hn⟩ := hm (code F e (H 0)) (Fintype.card (Is 0)) Fintype.card_pos
  refine ⟨L, hL, ?_⟩
  intro P rounds cap C μ β hC hμ hs hc hf hb hd
  have h := distance_from_tables H F e P hC hμ hs hc hf hb hd
  exact ⟨fun hp => hy (h.1 hp), fun hp => hn (h.2 hp)⟩

end TableCode

#print axioms TableCode.distance_from_tables
#print axioms TableCode.rank_from_tables
