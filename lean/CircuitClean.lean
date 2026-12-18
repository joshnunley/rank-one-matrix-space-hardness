import PointSupply
open Finset WeightedTables Shortening TableCode AxisFit
open scoped Classical
noncomputable section
namespace Transport
variable {F A B I J : Type} [Field F] [Fintype A] [Fintype B]
    {H : Checks I A J B} {M N : ℕ} {e : ℝ}

/-- Remove all labels failing any local predicate, charging a union
bound over the actual list of predicates at this table. -/
theorem discard {x : A → F} {P : Finset (A → Prop)} (hP : P.card ≤ N)
    (he : 0 ≤ e) (hc : ∀ q ∈ P, ((faults x q).card : ℝ) ≤ e) :
    ∃ y : A → F, supp y ⊆ supp x ∧ dist y x ≤ N*e ∧
      (∀ a ∈ supp y, ∀ q ∈ P, q a) ∧ ∀ a ∈ supp y, y a = x a := by
  let U := P.biUnion (faults x)
  let y := keep (supp x \ U) x
  have ht : (U.card:ℝ) ≤ N*e := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=P) (t:=faults x))
    rw [Nat.cast_sum] at hh
    have hl := hh.trans (sum_le_sum hc)
    rw [sum_const,nsmul_eq_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP) he)
  have hs (a : A) (ha : a ∈ supp y) : a ∈ supp x \ U := by
    by_contra h
    exact mem_supp.mp ha (if_neg h)
  refine ⟨y,fun a ha => (mem_sdiff.mp (hs a ha)).1,?_,?_,fun a ha => if_pos (hs a ha)⟩
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ht
    intro a ha
    by_contra hn
    apply mem_dif.mp ha
    by_cases hm : a ∈ supp x
    · exact if_pos (mem_sdiff.mpr ⟨hm,hn⟩)
    · have hz : x a = 0 := not_ne_iff.mp (fun h => hm (mem_supp.mpr h))
      simp [y,keep,hz]
  intro a ha q hq
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (hs a ha)
  by_contra h
  exact hn (mem_biUnion.mpr ⟨q,hq,mem_faults.mpr ⟨hm,h⟩⟩)

def Clean (H : Checks I A J B) (y : I → A → F) (M : ℕ) (loss error : ℝ) : Prop :=
  (∀ i, (supp (y i)).card ≤ M) ∧
  (∃ i, (M : ℝ) ≤ size (y i) + loss) ∧
  (∀ i, ∀ a ∈ supp (y i), H.allowed i a) ∧
  (∀ j, dist (push (H.lhs j) (y (H.left j))) (push (H.rhs j) (y (H.right j))) ≤ error)

def Bounded (H : Checks I A J B) (N : ℕ) : Prop :=
  ∀ i, ∃ P : Finset (A → Prop), P.card ≤ N ∧ ∀ q, q ∈ P ↔ q ∈ H.predicates i

theorem clean_tables (h : Bounded H N) (he : 0 ≤ e) (hx : Within F H M e) :
    ∃ y : I → A → F, Clean H y M ((N+1:ℝ)*e) ((2*N+1:ℝ)*e) := by
  obtain ⟨x,hm,⟨i,hi⟩,hp,hq⟩ := hx
  have hc (j : I) : ∃ y : A → F, supp y ⊆ supp (x j) ∧ dist y (x j) ≤ N*e ∧
      ∀ a ∈ supp y, H.allowed j a := by
    obtain ⟨P,hP,hh⟩ := h j
    obtain ⟨y,hy,hd,hv,_⟩ := discard (x:=x j) hP he (fun q hq => hp j q ((hh q).mp hq))
    exact ⟨y,hy,hd,fun a ha q hq => hv a ha q ((hh q).mpr hq)⟩
  choose y hy hd hv using hc
  refine ⟨y,fun j => (card_le_card (hy j)).trans (hm j),⟨i,?_⟩,hv,?_⟩
  · change (M:ℝ) ≤ size (x i) + e at hi
    have ht := sizes (x i) (y i)
    rw [Shortening.symm] at ht
    linarith only [hi,ht,hd i]
  · intro j
    have hz := bridge (H.lhs j) (H.rhs j) (hd (H.left j)) (hd (H.right j))
      (show Shortening.dist _ _ ≤ e from hq j)
    linarith only [hz]

/-- This leaves extraction on fully admissible circuit labels. -/
theorem extracts_of_clean {K T U : Type} [Field K] [Fintype T] [Nonempty T]
    {n s D cap : ℕ} {C : ClauseSet U} {β δ : ℝ} {v : T → K} {R : Reader K C n s D}
    (h : Bounded H N) (hβ : 0 ≤ β)
    (hc : ∀ M : ℕ, 0 < M → M ≤ cap → ∀ y : I → A → F,
      Clean H y M ((N+1:ℝ)*(β*M)) ((2*N+1:ℝ)*(β*M)) →
      ∃ (L : Cube T n → Type) (_fin : ∀ x, Fintype (L x)), Nonempty (Paths R v L δ)) :
    Extracts F H R v cap β δ := by
  intro M hm hu hx
  obtain ⟨y,hy⟩ := clean_tables h (by positivity) hx
  exact hc M hm hu y hy

/-- A sufficient small-error inequality for the route budget in
paths_of_supply. Here k is the largest cleaned support size. -/
theorem room_for_paths {n B : ℕ} {a k : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (he : e ≤ a) (hs : 1200*(n:ℝ)^3*(B+1)*a < k) :
    2*n*a + n*(2*n*a+n*(14*a)) <
      (1/(64*(n:ℝ)*(B+1)))*(k-2*a-n*(a+e)) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ B+1 := by simp
  have h3 : 1 ≤ (n:ℝ)^2 := one_le_pow₀ h1
  have h4 : 0 ≤ (n:ℝ)^2 * (B+1)*a := by positivity
  have h5 : (n:ℝ)*a ≤ (n:ℝ)^3*(B+1)*a := by
    calc
      _ ≤ (n:ℝ)*(n:ℝ)^2*a := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h3) ha
      _ = (n:ℝ)^3*1*a := by ring
      _ ≤ _ := by gcongr
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith only [hs,h5,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right h1 ha,mul_le_mul_of_nonneg_right h1 h4,
    show 0 ≤ (n:ℝ)^3*(B+1)*a by positivity]

/-- With d = 3b and individual degree 2b, the paper's error
allowance 2 b^(-20) suffices already for b at least three. -/
theorem digit_room {b : ℕ} {a k : ℝ} (hb : 3 ≤ b) (ha : 0 ≤ a) (hk : 0 < k)
    (h : (b:ℝ)^20 * a ≤ 2*k) :
    1200*(↑(3*b:ℕ):ℝ)^3*((↑(2*b:ℕ):ℝ)+1)*a < k := by
  have h1 : (3:ℝ) ≤ b := by exact_mod_cast hb
  have h2 : (3:ℝ)^16 ≤ (b:ℝ)^16 := by gcongr
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz,mul_zero]; exact hk
  have h3 : 0 < (b:ℝ)^4*a := by positivity
  have h4 := mul_le_mul_of_nonneg_right (show 1 ≤ (b:ℝ) by linarith only [h1])
    (show 0 ≤ (b:ℝ)^3*a by positivity)
  linarith only [h,h4,mul_le_mul_of_nonneg_right h2 h3.le,h3]

#print axioms extracts_of_clean
#print axioms room_for_paths
#print axioms digit_room
end Transport
