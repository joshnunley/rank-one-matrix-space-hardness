import MakeReader
open AxisFit Transport Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer.Address
variable {I T : Type} [Field T] [Fintype I] {b : ℕ} (E : Address T I b) (F : ClauseSet I)

def lhs (w : I → Bool) (j : Eqn) :=
  E.expression F (RingHom.id _) j (E.assign w)

theorem lhs_degree (w : I → Bool) (j : Eqn) : (E.lhs F w j).totalDegree ≤ 6*b*b := by
  have h (s : Bool) (c : Fin 3) : (bad s (E.assign w c)).totalDegree ≤ b*b := by
    cases s
    · exact E.assign_deg w c
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (E.assign_deg w c))
  have ha (c : Fin 3) : (E.assign w 0 - E.assign w c).totalDegree ≤ b*b :=
    (totalDegree_sub _ _).trans (max_le (E.assign_deg w _) (E.assign_deg w _))
  have hh : (E.assign w 0 - 1).totalDegree ≤ b*b :=
    (totalDegree_sub _ _).trans (max_le (E.assign_deg w 0) (by simp))
  unfold lhs
  cases j with
  | boolean =>
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (E.assign_deg w 0) hh).trans (by nlinarith))
  | agree₂ =>
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (E.select_deg diag) (ha 1)).trans (by nlinarith))
  | agree₃ =>
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (E.select_deg diag) (ha 2)).trans (by nlinarith))
  | clause s t u =>
    have h1 := (totalDegree_mul _ _).trans (Nat.add_le_add (E.select_deg (uses F s t u)) (h s 0))
    have h2 := (totalDegree_mul _ _).trans (Nat.add_le_add h1 (h t 1))
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add h2 (h u 2)).trans (by nlinarith))

theorem lhs_grid {w : I → Bool} (hw : Satisfies F w) (j : Eqn)
    (z : Fin (3*b) → T) (hz : ∀ i, z i ∈ E.box) : eval z (E.lhs F w j) = 0 := by
  rw [lhs,E.map_expression]
  have ha {c d : Fin 3} (h : ∀ x : Fin 3 → I, diag x → x c = x d) :
      eval z (E.select diag) * (eval z (E.assign w c) - eval z (E.assign w d)) = 0 := by
    by_cases ht : eval z (E.select diag) = 0
    · rw [ht,zero_mul]
    obtain ⟨x,hx,rfl⟩ := E.select_ne diag hz ht
    rw [E.assign_slot,E.assign_slot,h _ hx,sub_self,mul_zero]
  cases j with
  | boolean =>
    rcases E.boolean w 0 hz with h|h <;> simp [expression,h]
  | agree₂ => exact ha fun _ h => h.1
  | agree₃ => exact ha fun _ h => h.2
  | clause s t u =>
    by_cases ht : eval z (E.select (uses F s t u)) = 0
    · simp [expression,ht]
    obtain ⟨x,hx,rfl⟩ := E.select_ne _ hz ht
    have hf (c : Fin 3) : bad (w (x c)) (eval (E.slot x) (E.assign w c)) = 0 := by
      rw [E.assign_slot]
      cases w (x c) <;> simp [bad]
    rcases hw _ _ _ _ _ _ hx with h|h|h
    · subst s; simp [expression,hf]
    · subst t; simp [expression,hf]
    · subst u; simp [expression,hf]

structure Witness where
  data : Fin (arity (3*b)) → Poly T (3*b)
  degree : ∀ i, (data i).totalDegree ≤ 6*b*b
  equations : ∀ j, E.check F (RingHom.id _) j data = 0
  separate : ∀ a, ∀ i ∈ E.out a, ∀ {R : Type} [CommRing R] (φ : T →+* R)
    (x y : Fin (3*b) → R), (∀ j : Fin (3*b), j.val ≠ i → x j = y j) →
    eval₂Hom φ x (data a) = eval₂Hom φ y (data a)

theorem witness (hb : 0 < b) {w : I → Bool} (hw : Satisfies F w) : Nonempty (E.Witness F) := by
  have hn : E.box.Nonempty := card_pos.mp (by rw [E.size]; exact hb)
  choose g hg he using fun j => quotient E.box hn (E.lhs F w j)
    (E.lhs_degree F w j) (E.lhs_grid F hw j)
  let f (i : Fin (arity (3*b))) :=
    Sum.elim (E.assign w) (fun z : Eqn × Fin (3*b) => g z.1 z.2) ((ids (3*b)).symm i)
  have hf : f ∘ copy (3*b) = E.assign w := by
    funext c
    simp [f,copy]
  have hx (j : Eqn) (i : Fin (3*b)) : f (aux (3*b) j i) = g j i := by simp [f,aux]
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i
    obtain ⟨c|⟨j,k⟩,rfl⟩ := (ids _).surjective i
    · change (f (copy _ c)).totalDegree ≤ _
      rw [show f (copy _ c) = E.assign w c from congrFun hf c]
      exact (E.assign_deg w c).trans (by nlinarith)
    · change (f (aux _ j k)).totalDegree ≤ _
      rw [hx]
      exact hg j k
  · intro j
    simp only [check,hf,hx,RingHom.id_apply]
    exact sub_eq_zero.mpr (he j)
  intro a i hi R _ φ x y heq
  obtain ⟨c|⟨j,k⟩,rfl⟩ := (ids _).surjective a
  · change i ∈ E.out (copy _ c) at hi
    rw [E.out_copy] at hi
    obtain ⟨hi,hc⟩ := hi
    change eval₂Hom φ x (f (copy _ c)) = eval₂Hom φ y (f (copy _ c))
    rw [show f (copy _ c) = E.assign w c from congrFun hf c]
    apply E.assign_same
    intro j
    apply heq
    intro h
    apply hc
    have ht : (⟨i,hi⟩ : Fin (3*b)) = E.part c j := Fin.ext h.symm
    rw [ht,part,Equiv.symm_apply_apply]
  · change i ∈ E.out (aux _ j k) at hi
    rw [E.out_aux] at hi
    contradiction

end Outer.Address
#print axioms Outer.Address.lhs_grid
#print axioms Outer.Address.witness
