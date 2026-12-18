import Schedule
open TableCode WeightedTables Shortening Finset
open scoped Classical
noncomputable section
namespace Transport
variable {I J A B D E F : Type} [Field F] [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    {H : Checks I A J D} {G : Checks I B J E} {M : ℕ} {loss e : ℝ}

/-- Change the alphabet while preserving both the table sites and
the comparison sites. The output map only has to commute on valid
inputs. -/
structure Recode (H : Checks I A J D) (G : Checks I B J E) where
  input : A ↪ B
  output : D ↪ E
  left : G.left = H.left
  right : G.right = H.right
  allowed : ∀ i b, G.allowed i b ↔ ∃ a, H.allowed i a ∧ input a = b
  lhs : ∀ j a, H.allowed (H.left j) a → G.lhs j (input a) = output (H.lhs j a)
  rhs : ∀ j a, H.allowed (H.right j) a → G.rhs j (input a) = output (H.rhs j a)

omit [Fintype A] [Fintype B] [Fintype D] [Fintype E] in
theorem Recode.consistent (R : Recode H G) (x : I → A) (h : Consistent H x) :
    Consistent G (R.input ∘ x) := by
  refine ⟨fun i => (R.allowed _ _).mpr ⟨x i,h.1 i,rfl⟩,fun j => ?_⟩
  rw [R.left,R.right,Function.comp_apply,Function.comp_apply,R.lhs _ _ (h.1 _),
    R.rhs _ _ (h.1 _),h.2]

omit [Fintype B] in
theorem push_agree {f g : A → B} {x : A → F} (h : ∀ a ∈ supp x, f a = g a) :
    push f x = push g x := by
  funext b
  apply sum_congr rfl
  intro a _
  by_cases ha : x a = 0
  · simp [ha]
  · rw [h _ (mem_supp.mpr ha)]

theorem Recode.clean [Nonempty A] [Nonempty D] (R : Recode H G)
    {y : I → B → F} (h : Clean G y M loss e) : ∃ x : I → A → F, Clean H x M loss e := by
  let f := Function.invFun R.input
  let g := Function.invFun R.output
  let x (i : I) := push f (y i)
  have hi : Function.LeftInverse f R.input := Function.leftInverse_invFun R.input.injective
  have ho : Function.LeftInverse g R.output := Function.leftInverse_invFun R.output.injective
  have hu (i : I) (b : B) (hb : b ∈ supp (y i)) :
      H.allowed i (f b) ∧ R.input (f b) = b := by
    obtain ⟨a,ha,rfl⟩ := (R.allowed _ _).mp (h.2.2.1 i b hb)
    rw [hi a]
    exact ⟨ha,rfl⟩
  have he (i : I) : push R.input (x i) = y i := by
    unfold x
    rw [push_comp]
    exact (push_agree (g:=id) (fun b hb => (hu i b hb).2)).trans (push_id _)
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
  have h1 : push (H.lhs j ∘ f) (y (H.left j)) = push (g ∘ G.lhs j) (y (H.left j)) := by
    apply push_agree
    intro b hb
    obtain ⟨a,ha,rfl⟩ := (R.allowed _ _).mp (h.2.2.1 _ b hb)
    rw [Function.comp_apply,Function.comp_apply,hi a,R.lhs _ _ ha,ho]
  have h2 : push (H.rhs j ∘ f) (y (H.right j)) = push (g ∘ G.rhs j) (y (H.right j)) := by
    apply push_agree
    intro b hb
    obtain ⟨a,ha,rfl⟩ := (R.allowed _ _).mp (h.2.2.1 _ b hb)
    rw [Function.comp_apply,Function.comp_apply,hi a,R.rhs _ _ ha,ho]
  rw [h1,h2]
  exact hx

end Transport
#print axioms Transport.Recode.consistent
#print axioms Transport.Recode.clean
