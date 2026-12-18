import ClauseQueries
open AxisFit Transport Shortening Finset Polynomial Module
open scoped Classical
noncomputable section
namespace Outer.Address
variable {T I : Type} [Field T] [Fintype I] {b : ℕ} (E : Address T I b)

theorem detector (h : ℕ) (x : Cube T (3*b)) (jt : Eqn × T) :
    ∃ d : Detector T I T (Array T b h), ∀ F a,
      E.testValue F h x jt a ↔ d.eval F a := by
  let φ := (evalRingHom jt.2).comp (specialize h x)
  let p (i : Fin (arity (3*b))) := valAt (B:=degree b) (w:=digitsWidth b h) jt.2 i
  let q := ∑ i, φ (vanish E.box i) • p (aux (3*b) jt.1 i)
  let z : Array T b h →ₗ[T] Tag T :=
    LinearMap.pi ![p (copy _ 0),p (copy _ 1),p (copy _ 2),q]
  refine ⟨⟨z,E.lookup φ jt.1⟩,?_⟩
  intro F a
  change E.testValue F h x jt a ↔ (E.lookup φ jt.1 (z a)).eval F
  rw [E.lookup_exact]
  have hc : (fun i : Fin 3 => z a i.castSucc) =
      (evalRingHom jt.2 ∘ pointValue a) ∘ copy (3*b) := by
    funext i
    fin_cases i <;> rfl
  have hd : z a 3 = ∑ i, φ (vanish E.box i) * evalRingHom jt.2 (pointValue a (aux _ jt.1 i)) := by
    change q a = _
    unfold q
    rw [LinearMap.sum_apply]
    rfl
  rw [testValue,E.map_check,check,hc,hd]
  rfl

theorem shared_points [Fintype T] (h : ℕ) (x : Cube T (3*b))
    (hp : 4*digitsWidth b h < Fintype.card T) :
    Shared T T (11 * Fintype.card T) (fun F (a : Array T b h) => E.pointPass F h x a) := by
  choose d hd using E.detector h x
  apply shared_index d
  · intro F a
    simp only [← hd]
    constructor
    · intro ha j
      rw [testValue,ha j.1,map_zero]
    · intro ha j
      apply eq_of_degrees_lt_of_eval_finset_eq (univ : Finset T)
      · rw [card_univ]
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          ((E.check_degree F h x (Nat.succ_pos _) (Nat.le_succ _) a j).trans_lt hp))
      · simp
      intro t _
      rw [eval_zero]
      exact ha (j,t)
  · rw [Fintype.card_prod,show Fintype.card Eqn = 11 by decide]

theorem shared_rules [Fintype T] (h : ℕ) (hp : 4*digitsWidth b h < Fintype.card T)
    (r : Site T (3*b)) :
    Shared T T (tests b h (Fintype.card T)) (fun F => E.rules F h r) := by
  have hs : finrank T (Array T b h) = Outer.size b h := label_dim
  rcases covered r with ⟨x,rfl⟩|⟨i,hi,x,rfl⟩|⟨i,hi,j,hj,hn,x,rfl⟩
  · have h1 := linear_tests (pointSpace T (arity (3*b)) (degree b) (digitsWidth b h))
    rw [hs] at h1
    exact shared_pair (shared_const h1) (E.shared_points h x hp)
  · have h1 := linear_tests (lineSpace T (degree b) (digitsWidth b h) h
      {k : Fin (arity (3*b)) | i ∈ E.out k})
    rw [hs] at h1
    have he : (fun F => E.rules F h (face i i x)) = fun _ a =>
        (Padded a ∧ flat h {k | i ∈ E.out k} a) ∧ True := by
      funext F a
      exact propext ((E.on_line F h hi x a).trans ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩)
    rw [he]
    exact shared_const (together h1 (vacant _ _ _))
  · have he : (fun F => E.rules F h (face i j x)) = fun _ _ => True :=
      funext fun F => funext fun a => propext (iff_true_intro (E.on_plane F h hi hj hn x a))
    rw [he]
    exact shared_const (vacant _ _ _)

end Outer.Address
#print axioms Outer.Address.shared_rules
