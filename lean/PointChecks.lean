import LocalTests
open AxisFit Transport Shortening Finset Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {T K I : Type} [Field T] [Field K] [Fintype I] {n s b h w B : ℕ}

def gridPoint (h : ℕ) (x : Cube T n) (i : Fin n) := node h (coord n i x)
def specialize (h : ℕ) (x : Cube T n) : Poly T n →+* T[X] :=
  MvPolynomial.eval₂Hom C (gridPoint h x)

theorem specialized (h : ℕ) (x : Cube T n) (f : Poly T n) (hf : f.totalDegree ≤ B) :
    (specialize h x f).natDegree ≤ B*h :=
  substitute_degree (gridPoint h x) _ natDegree_C (fun i => (node_deg h (coord n i x)).le) f hf

theorem coord_sample (v : T → K) (x : Cube T n) (i : Fin n) :
    coord n i (sample v n x) = v (coord n i x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih x.2 i

theorem eval_specialize (φ : T[X] →+* K) (h : ℕ) (x : Cube T n) :
    φ.comp (specialize h x) = atCube (φ.comp C) (sample (φ ∘ node h) n x) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,specialize,atCube,MvPolynomial.eval₂Hom_C]
  intro i
  simp only [RingHom.comp_apply,specialize,atCube,MvPolynomial.eval₂Hom_X',coord_sample,
    Function.comp_apply,gridPoint]

def valAt (t : T) (j : Fin s) : Label T s B w →ₗ[T] T :=
  (leval t).comp ((unroll T w).comp (show Label T s B w →ₗ[T] (Fin w → T) from
    { toFun := fun a => a j 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }))

namespace Address
variable (E : Address T I b) (F : ClauseSet I)

def pointPass (h : ℕ) (x : Cube T (3*b)) (a : Label T (arity (3*b)) B w) :=
  ∀ j, E.check F (specialize h x) j (pointValue a) = 0

def testValue (h : ℕ) (x : Cube T (3*b)) (jt : Eqn × T) (a : Label T (arity (3*b)) B w) :=
  evalRingHom jt.2 (E.check F (specialize h x) jt.1 (pointValue a)) = 0

theorem four_forms (h : ℕ) (x : Cube T (3*b)) (jt : Eqn × T) :
    SmallTest T (E.testValue (B:=B) (w:=w) F h x jt) := by
  let φ := (evalRingHom jt.2).comp (specialize h x)
  let p (i : Fin (arity (3*b))) := valAt (B:=B) (w:=w) jt.2 i
  let q := ∑ i, φ (vanish E.box i) • p (aux (3*b) jt.1 i)
  let z : Label T (arity (3*b)) B w →ₗ[T] Tag T :=
    LinearMap.pi ![p (copy _ 0),p (copy _ 1),p (copy _ 2),q]
  refine ⟨z,fun y => E.expression F φ jt.1 (fun i => y i.castSucc) - y 3 = 0,?_⟩
  funext a
  have hc : (fun i : Fin 3 => z a i.castSucc) =
      (evalRingHom jt.2 ∘ pointValue a) ∘ copy (3*b) := by
    funext i
    fin_cases i <;> rfl
  have hd : z a 3 = ∑ i, φ (vanish E.box i) * evalRingHom jt.2 (pointValue a (aux _ jt.1 i)) := by
    change q a = _
    unfold q
    rw [LinearMap.sum_apply]
    rfl
  dsimp only
  rw [testValue,E.map_check,check,hc,hd]
  rfl

theorem check_degree (h : ℕ) (x : Cube T (3*b)) (hw : 0 < w)
    (hs : (6*b*b)*h ≤ w) (a : Label T (arity (3*b)) B w) (j : Eqn) :
    (E.check F (specialize h x) j (pointValue a)).natDegree ≤ 4*w := by
  have ha (i : Fin (arity (3*b))) : (pointValue a i).natDegree ≤ w :=
    (unroll_nat hw (a i 0 0)).le
  let v := pointValue a ∘ copy (3*b)
  have hv (i : Fin 3) : (v i).natDegree ≤ w := ha _
  have hf (s : Bool) (i : Fin 3) : (bad s (v i)).natDegree ≤ w := by
    cases s
    · exact hv _
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (hv _))
  have hc (P : (Fin 3 → I) → Prop) : (specialize h x (E.select P)).natDegree ≤ w :=
    (specialized h x _ ((E.select_deg P).trans (by gcongr; norm_num : 3*b*b ≤ 6*b*b))).trans hs
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · have hm (i : Fin 3) : (v 0 - v i).natDegree ≤ w :=
      (natDegree_sub_le _ _).trans (max_le (hv _) (hv _))
    cases j with
    | boolean =>
      have ht : (v 0 - 1).natDegree ≤ w := (natDegree_sub_le _ _).trans (max_le (hv _) (by simp))
      exact natDegree_mul_le.trans ((Nat.add_le_add (hv 0) ht).trans (by omega))
    | agree₂ => exact natDegree_mul_le.trans ((Nat.add_le_add (hc diag) (hm 1)).trans (by omega))
    | agree₃ => exact natDegree_mul_le.trans ((Nat.add_le_add (hc diag) (hm 2)).trans (by omega))
    | clause s t u =>
      have h1 := natDegree_mul_le.trans (Nat.add_le_add (hc (uses F s t u)) (hf s 0))
      have h2 := natDegree_mul_le.trans (Nat.add_le_add h1 (hf t 1))
      exact natDegree_mul_le.trans ((Nat.add_le_add h2 (hf u 2)).trans (by omega))
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hm : (vanish E.box i).totalDegree ≤ 6*b*b :=
    (vanish_deg E.box i).trans (by rw [E.size]; nlinarith [Nat.le_mul_self b])
  exact natDegree_mul_le.trans ((Nat.add_le_add ((specialized h x _ hm).trans hs)
    (ha _)).trans (by omega))

theorem point_tests [Fintype T] (h : ℕ) (x : Cube T (3*b)) (hw : 0 < w)
    (hs : (6*b*b)*h ≤ w) (hp : 4*w < Fintype.card T) :
    LocalTests T (11 * Fintype.card T) (E.pointPass (B:=B) (w:=w) F h x) := by
  apply indexed _ (E.four_forms F h x)
  · intro a
    constructor
    · intro ha j
      rw [testValue,ha j.1,map_zero]
    · intro ha j
      apply eq_of_degrees_lt_of_eval_finset_eq (univ : Finset T)
      · rw [card_univ]
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          ((E.check_degree F h x hw hs a j).trans_lt hp))
      · simp
      intro t _
      rw [eval_zero]
      exact ha (j,t)
  · rw [Fintype.card_prod,show Fintype.card Eqn = 11 by decide]

end Address
end Outer
#print axioms Outer.Address.point_tests
