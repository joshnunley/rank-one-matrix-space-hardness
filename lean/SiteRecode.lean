import LabelAgreement
open TableCode WeightedTables Shortening Finset
open scoped Classical
noncomputable section
namespace Transport
variable {I J A B D E F : Type} [Field F] [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    {H : Checks I A J D} {G : Checks I B J E} {M : ℕ} {loss e : ℝ}

/-- Change the alphabet while preserving both the table sites and
the comparison sites. The output map only has to commute on valid
inputs. -/
structure AtSite (H : Checks I A J D) (G : Checks I B J E) where
  input : I → A ↪ B
  output : D ↪ E
  left : G.left = H.left
  right : G.right = H.right
  allowed : ∀ i b, G.allowed i b ↔ ∃ a, H.allowed i a ∧ input i a = b
  lhs : ∀ j a, H.allowed (H.left j) a → G.lhs j (input (H.left j) a) = output (H.lhs j a)
  rhs : ∀ j a, H.allowed (H.right j) a → G.rhs j (input (H.right j) a) = output (H.rhs j a)

omit [Fintype A] [Fintype B] [Fintype D] [Fintype E] in
theorem AtSite.consistent (R : AtSite H G) (x : I → A) (h : Consistent H x) :
    Consistent G (fun i => R.input i (x i)) := by
  refine ⟨fun i => (R.allowed _ _).mpr ⟨x i,h.1 i,rfl⟩,fun j => ?_⟩
  rw [R.left,R.right,R.lhs _ _ (h.1 _),
    R.rhs _ _ (h.1 _),h.2]

omit [Fintype B] in
theorem push_eq_on_supp {f g : A → B} {x : A → F} (h : ∀ a ∈ supp x, f a = g a) :
    push f x = push g x := by
  funext b
  apply sum_congr rfl
  intro a _
  by_cases ha : x a = 0
  · simp [ha]
  · rw [h _ (mem_supp.mpr ha)]

theorem AtSite.clean [Nonempty A] [Nonempty D] (R : AtSite H G)
    {y : I → B → F} (h : Clean G y M loss e) : ∃ x : I → A → F, Clean H x M loss e := by
  let f (i : I) := Function.invFun (R.input i)
  let g := Function.invFun R.output
  let x (i : I) := push (f i) (y i)
  have hi (i : I) : Function.LeftInverse (f i) (R.input i) := Function.leftInverse_invFun (R.input i).injective
  have ho : Function.LeftInverse g R.output := Function.leftInverse_invFun R.output.injective
  have hu (i : I) (b : B) (hb : b ∈ supp (y i)) :
      H.allowed i (f i b) ∧ R.input i (f i b) = b := by
    obtain ⟨a,ha,rfl⟩ := (R.allowed _ _).mp (h.2.2.1 i b hb)
    rw [hi i a]
    exact ⟨ha,rfl⟩
  have he (i : I) : push (R.input i) (x i) = y i := by
    unfold x
    rw [push_comp]
    exact (push_eq_on_supp (g:=id) (fun b hb => (hu i b hb).2)).trans (push_id _)
  refine ⟨x,fun i => (contraction _ _).trans (h.1 i),?_,?_,?_⟩
  · obtain ⟨i,hh⟩ := h.2.1
    rw [← he i] at hh
    exact ⟨i,hh.trans (add_le_add (Nat.cast_le.mpr (contraction _ _)) le_rfl)⟩
  · intro i a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (support_image _ _ ha)
    exact (hu i b hb).1
  intro j
  have hx := (shrink g _ _).trans (h.2.2.2 j)
  rw [R.left,R.right,push_comp,push_comp] at hx
  unfold x
  rw [push_comp,push_comp]
  have h1 : push (H.lhs j ∘ f (H.left j)) (y (H.left j)) = push (g ∘ G.lhs j) (y (H.left j)) := by
    apply push_eq_on_supp
    intro b hb
    obtain ⟨a,ha,rfl⟩ := (R.allowed _ _).mp (h.2.2.1 _ b hb)
    rw [Function.comp_apply,Function.comp_apply,hi _ a,R.lhs _ _ ha,ho]
  have h2 : push (H.rhs j ∘ f (H.right j)) (y (H.right j)) = push (g ∘ G.rhs j) (y (H.right j)) := by
    apply push_eq_on_supp
    intro b hb
    obtain ⟨a,ha,rfl⟩ := (R.allowed _ _).mp (h.2.2.1 _ b hb)
    rw [Function.comp_apply,Function.comp_apply,hi _ a,R.rhs _ _ ha,ho]
  rw [h1,h2]
  exact hx

end Transport
#print axioms Transport.AtSite.consistent
#print axioms Transport.AtSite.clean

open Module Finset WeightedTables Shortening TableCode AxisFit DistanceRank Filter
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {T K U I A J D F Q : Type} [Fintype T] [Field T] [Field K] [Field Q]
    [Field F] [Fintype A] [Fintype D] {C : ClauseSet U}
    {v : T → K} {H : Checks I A J D} {b s p cap rows digits w h l N : ℕ} {ν β : ℝ}

theorem AtSite.extracts (F : Type) [Field F] [CharP T p] {n z : ℕ} {R : Reader K C n s z}
    {A' D' : Type} [Fintype A'] [Fintype D'] [Nonempty A] [Nonempty D]
    {G : Checks I A' J D'} (W : AtSite H G)
    (S : SliceSpec R v H) (d : S.Encoding rows digits w h) (hb : 3 ≤ b)
    (hn : 0 < n) (hn' : n ≤ 3*b) (hz : z ≤ 2*b)
    (hr : EvalRoom T p cap rows digits w h l ν)
    (hc : Bounded G N) (hv : 0 ≤ ν) (hβ : 0 ≤ β)
    (ht : (N+1:ℝ)*β ≤ 1/2)
    (he : (b:ℝ)^20*(ν+(2*N+1:ℝ)*β) ≤ 1) : Extracts F G R v cap β (1/(64*(n:ℝ)*(z+1))) := by
  apply extracts_of_clean hc hβ
  intro M hM hm y' hy'
  obtain ⟨y,hy⟩ := W.clean hy'
  let k := (M:ℝ) - (N+1:ℝ)*(β*M)
  let e := (2*N+1:ℝ)*(β*M)
  let a := ν*M+e
  have hh : (M:ℝ) ≤ 2*k := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) M)]
  have hk : 0 < k := by linarith only [hh,Nat.cast_pos (α:=ℝ) |>.mpr hM]
  have ha : 0 ≤ a := by unfold a e; positivity
  have h1 : e ≤ a := le_add_of_nonneg_left (by positivity)
  have h2 : (b:ℝ)^20*a ≤ 2*k := by
    unfold a e
    linarith only [hh,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) M)]
  have h3 : (S.grid y hy.2.2.1).Large k := by
    apply S.large
    obtain ⟨u,hu⟩ := hy.2.1
    exact ⟨u,sub_le_iff_le_add.mpr hu⟩
  have h4 := S.budget hy hm hv (S.sparse d hr)
  refine ⟨S.labels y,inferInstance,h4.paths ha h1 hn h3 (lt_of_le_of_lt ?_ (digit_room hb ha hk h2))⟩
  gcongr


end Transport
#print axioms Transport.AtSite.extracts
