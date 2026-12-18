import BlockIndex
open AxisFit Transport Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {T σ τ I : Type} [Field T] [Fintype τ] {b : ℕ}

def indicator (S : Finset T) (j : τ → σ) (z : τ → T) : MvPolynomial σ T :=
  ∏ i, ∏ t ∈ S.erase (z i), C ((z i - t)⁻¹) * (X (j i) - C t)

theorem indicator_degree (S : Finset T) (j : τ → σ) (z : τ → T) :
    (indicator S j z).totalDegree ≤ Fintype.card τ * S.card := by
  apply (prod_degree _ _).trans
  have h (i : τ) : (∏ t ∈ S.erase (z i), C ((z i - t)⁻¹) * (X (j i) - C t)).totalDegree ≤
      S.card := by
    apply (prod_degree _ _).trans
    refine le_trans (sum_le_sum (g:=fun _ => 1) fun t _ =>
      (totalDegree_mul _ _).trans ?_) ?_
    · rw [totalDegree_C,zero_add]
      exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    simpa using card_le_card (erase_subset (z i) S)
  simpa using sum_le_sum (s:=univ) fun i _ => h i

theorem indicator_eval (S : Finset T) (j : τ → σ) (z : τ → T)
    {x : σ → T} (hx : ∀ i, x i ∈ S) :
    eval x (indicator S j z) = if x ∘ j = z then 1 else 0 := by
  simp only [indicator,map_prod,map_sub,map_mul,eval_C,eval_X]
  split
  · next he =>
    apply prod_eq_one
    intro i _
    apply prod_eq_one
    intro t ht
    have hi : x (j i) = z i := congrFun he i
    rw [hi]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (mem_erase.mp ht).1.symm)
  · next he =>
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => he (funext h))
    refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.mpr ⟨hi,hx _⟩) ?_)
    simp

theorem indicator_same {R : Type} [CommRing R] (S : Finset T) (j : τ → σ) (z : τ → T)
    (φ : T →+* R) {x y : σ → R} (he : ∀ i, x (j i) = y (j i)) :
    eval₂Hom φ x (indicator S j z) = eval₂Hom φ y (indicator S j z) := by
  simp only [indicator,map_prod,map_sub,map_mul,eval₂Hom_C,eval₂Hom_X',he]

namespace Address
variable [Fintype I] (E : Address T I b)

def select (P : (Fin 3 → I) → Prop) : Poly T (3*b) :=
  ∑ x ∈ univ.filter P, indicator E.box id (E.slot x)

def part (c : Fin 3) (i : Fin b) := E.pos (c,i)

def assign (w : I → Bool) (c : Fin 3) : Poly T (3*b) :=
  ∑ a ∈ univ.filter (fun a => w a = true), indicator E.box (E.part c) (E.key a)

theorem select_deg (P : (Fin 3 → I) → Prop) : (E.select P).totalDegree ≤ 3*b*b := by
  apply totalDegree_finsetSum_le
  intro x _
  simpa only [Fintype.card_fin,E.size] using indicator_degree E.box id (E.slot x)

theorem assign_deg (w : I → Bool) (c : Fin 3) : (E.assign w c).totalDegree ≤ b*b := by
  apply totalDegree_finsetSum_le
  intro a _
  simpa only [Fintype.card_fin,E.size] using indicator_degree E.box (E.part c) (E.key a)

theorem select_hit (P : (Fin 3 → I) → Prop) (x : Fin 3 → I) (hp : P x) :
    eval (E.slot x) (E.select P) = 1 := by
  rw [select,map_sum,sum_eq_single x]
  · rw [indicator_eval _ _ _ (E.slot_mem x),Function.comp_id,if_pos rfl]
  · intro y _ hn
    rw [indicator_eval _ _ _ (E.slot_mem x),Function.comp_id,if_neg (fun h => hn (E.slot_inj h).symm)]
  · exact fun h => False.elim (h (mem_filter.mpr ⟨mem_univ _,hp⟩))

theorem select_ne (P : (Fin 3 → I) → Prop) {z : Fin (3*b) → T} (hz : ∀ i, z i ∈ E.box)
    (hn : eval z (E.select P) ≠ 0) : ∃ x, P x ∧ z = E.slot x := by
  rw [select,map_sum] at hn
  obtain ⟨x,hx,hh⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨x,(mem_filter.mp hx).2,?_⟩
  rw [indicator_eval _ _ _ hz] at hh
  exact by_contra fun h => hh (if_neg h)

theorem assign_key (w : I → Bool) (c : Fin 3) {z : Fin (3*b) → T} (hz : ∀ i, z i ∈ E.box)
    (a : I) (ha : z ∘ E.part c = E.key a) :
    eval z (E.assign w c) = if w a then 1 else 0 := by
  rw [assign,map_sum]
  have hzero (y : I) (hn : y ≠ a) : eval z (indicator E.box (E.part c) (E.key y)) = 0 := by
    rw [indicator_eval _ _ _ hz,if_neg (fun h => hn (E.key_inj (h.symm.trans ha)))]
  by_cases ht : w a = true
  · rw [if_pos ht,sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_univ _,ht⟩)
      (fun y _ hn => hzero y hn),indicator_eval _ _ _ hz,if_pos ha]
  rw [if_neg ht]
  apply sum_eq_zero
  intro y hy
  exact hzero y (fun h => ht (h ▸ (mem_filter.mp hy).2))

theorem assign_slot (w : I → Bool) (c : Fin 3) (x : Fin 3 → I) :
    eval (E.slot x) (E.assign w c) = if w (x c) then 1 else 0 := by
  apply E.assign_key w c (E.slot_mem x)
  funext i
  simp only [Function.comp_apply,part,slot,Equiv.symm_apply_apply]

theorem boolean (w : I → Bool) (c : Fin 3) {z : Fin (3*b) → T}
    (hz : ∀ i, z i ∈ E.box) :
    eval z (E.assign w c) = 0 ∨ eval z (E.assign w c) = 1 := by
  by_cases h : ∃ a, z ∘ E.part c = E.key a
  · obtain ⟨a,ha⟩ := h
    rw [E.assign_key w c hz a ha]
    split <;> simp
  left
  rw [assign,map_sum]
  apply sum_eq_zero
  intro a _
  rw [indicator_eval _ _ _ hz,if_neg (fun he => h ⟨a,he⟩)]

theorem assign_same {R : Type} [CommRing R] (φ : T →+* R) (w : I → Bool) (c : Fin 3)
    {x y : Fin (3*b) → R} (he : ∀ i, x (E.part c i) = y (E.part c i)) :
    eval₂Hom φ x (E.assign w c) = eval₂Hom φ y (E.assign w c) := by
  rw [assign,map_sum,map_sum]
  exact sum_congr rfl fun a _ => indicator_same _ _ _ _ he

end Address
end Outer
#print axioms Outer.Address.select_ne
#print axioms Outer.Address.boolean
