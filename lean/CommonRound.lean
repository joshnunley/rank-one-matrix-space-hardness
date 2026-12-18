import TemplateOuter
open Module Finset TableCode Shortening Transport AxisFit
open scoped Classical
noncomputable section
namespace Outer
namespace Template
variable {T I Q U : Type} [Field T] [Field Q] [Fintype I] [AddCommGroup U] [Module Q U]
    {d t k p cap len : ℕ} {μ : ℝ}
    (H : Template T I Q) (Z : Plan H.shape.code k)

def plan (C : ClauseSet I) : Plan (H.stage C).code k where
  embed := Z.embed
  take := Z.take
  cancel := Z.cancel
  tag g := (H.rule g).read
  guard g z := ((H.rule g).ask z).eval C
  test _ := rfl
  seq := Z.seq
  last := Z.last

variable (O : Observation Q H.shape.V U d t)
abbrev NodeIndex (H : Template T I Q) (k : ℕ) :=
  Node H.shape.I H.shape.J H.shape.P k

def query : NodeIndex H k → Tag Q → Query T I
  | .inl (.inr g) => (H.rule g).ask
  | _ => fun _ => Query.fixed True

theorem guard_query (C : ClauseSet I) (n : NodeIndex H k) (z : Tag Q) :
    (H.plan Z C).net.guard n z = (H.query n z).eval C := by
  rcases n with (i|g)|j <;> rfl

theorem has_detector (p : Network.Guard Q (NodeIndex H k)) :
    ∃ v : Detector T I Q (U × Tag Q), ∀ C : ClauseSet I, v.eval C = ((H.plan Z C).compile O).test p := by
  rcases p with ⟨⟨n,i⟩,_|_⟩
  · let D := (H.plan Z (blank I)).net
    obtain ⟨v,hv⟩ := fixed_detector (T:=T) (I:=I)
      (show SmallTest Q (fun x => x ∈ Set.range (O.pad (D.tag n) i)) from O.pad_small _ _)
    exact ⟨v,fun C => hv C⟩
  · refine ⟨⟨LinearMap.snd Q U (Tag Q),H.query n⟩,?_⟩
    intro C
    funext x
    exact (H.guard_query Z C n x.2).symm

theorem stage_eq (C : ClauseSet I) (f : H.shape.P → H.shape.V → Prop)
    (hf : ∀ p, SmallTest Q (f p)) (he : (fun p => (H.rule p).eval C) = f) :
    H.stage C = { H.shape with code := { H.shape.code with test := f, small := hf } } := by
  subst f
  rfl

def Single : Prop :=
  ∀ (i : H.shape.I) (x : H.shape.V), ∃ r : Query T I, ∀ C : ClauseSet I,
    (H.stage C).checks.allowed i x ↔ r.eval C

variable [Fintype Q]

theorem last_guard (H : Template T I Q) (Z : Plan H.shape.code k)
    (O : Observation Q H.shape.V (Fin (d+t) → Q) d t)
    (v : Network.Guard Q (NodeIndex H k) → Detector T I Q ((Fin (d+t) → Q) × Tag Q))
    (hv : ∀ p C, (v p).eval C = ((H.plan Z C).compile O).test p) :
    (Template.mk ((H.stage (blank I)).build (H.plan Z (blank I)) O) v).Single := by
  let S : Template T I Q := ⟨(H.stage (blank I)).build (H.plan Z (blank I)) O,v⟩
  change S.Single
  rintro ⟨n,i⟩ x
  let D := (H.plan Z (blank I)).net
  let P := x ∈ Set.range (O.pad (D.tag n) i)
  have he (C : ClauseSet I) :
      (S.stage C).checks.allowed (n,i) x ↔ P ∧ (H.query n x.2).eval C := by
    refine (S.allowed C (n,i) x).trans ?_
    change (∀ p : Network.Guard Q (NodeIndex H k), p.1 = (n,i) → (v p).eval C x) ↔ _
    simp only [hv]
    constructor
    · intro h
      exact ⟨h ((n,i),false) rfl,Eq.mp (H.guard_query Z C n x.2) (h ((n,i),true) rfl)⟩
    rintro ⟨hp,hq⟩ ⟨z,b⟩ hz
    change z = (n,i) at hz
    subst z
    cases b
    · exact hp
    exact Eq.mpr (H.guard_query Z C n x.2) hq
  by_cases hp : P
  · exact ⟨H.query n x.2,fun C => (he C).trans (and_iff_right hp)⟩
  exact ⟨Query.fixed False,fun C => (he C).trans ⟨fun h => False.elim (hp h.1),False.elim⟩⟩

theorem shared_step (H : Template T I Q) (Z : Plan H.shape.code k)
    (O : Observation Q H.shape.V (Fin (d+t) → Q) d t) :
    ∃ S : Template T I Q, S.shape = (H.stage (blank I)).build (H.plan Z (blank I)) O ∧ S.Single ∧
      ∀ C, S.stage C = (H.stage C).build (H.plan Z C) O := by
  choose v hv using H.has_detector Z O
  let S : Template T I Q := ⟨(H.stage (blank I)).build (H.plan Z (blank I)) O,v⟩
  refine ⟨S,rfl,H.last_guard Z O v hv,?_⟩
  intro C
  have he : (fun p => (v p).eval C) = ((H.plan Z C).compile O).test := funext (fun p => hv p C)
  exact S.stage_eq C _ ((H.plan Z C).compile O).small he

set_option maxHeartbeats 600000 in
theorem shorten [CharP Q p] (hw : H.shape.width = d+t+t) (hl : 2*H.shape.width+2 ≤ len)
    (hr : Room Q p d t cap μ) :
    ∃ S : Template T I Q, S.shape.width = d+t+4 ∧ H.shape.tables ≤ S.shape.tables ∧
      S.shape.count ≤ 20*(Fintype.card Q)^2*(H.shape.width+1)*H.shape.count ∧ S.Single ∧
      ∀ C, Replacement (S.stage C).checks (H.stage C).checks len cap μ := by
  let _ : FiniteDimensional Q H.shape.V := Module.Finite.of_finite
  let O := observe (K:=Q) (Nat.zero_lt_of_lt hr.depth) hr.degree (polynomialBasis hw)
  let s : Q →ₗ[Q] Tag Q := LinearMap.pi fun _ => LinearMap.id
  let r : Tag Q →ₗ[Q] Q := LinearMap.proj 0
  obtain ⟨Z⟩ := plan_exists H.shape.code (show finrank Q H.shape.V ≤ H.shape.width from le_rfl)
    s r (fun _ => rfl)
  obtain ⟨S,he,hg,hs⟩ := H.shared_step Z O
  refine ⟨S,?_,?_,?_,hg,?_⟩
  · rw [he]; exact (H.stage (blank I)).build_width (H.plan Z (blank I)) O
  · rw [he]; exact (H.stage (blank I)).build_tables (H.plan Z (blank I)) O
  · rw [he]; exact (H.stage (blank I)).build_size (H.plan Z (blank I)) O
  intro C
  rw [hs]
  exact (H.plan Z C).replacement O hl hr

end Template
end Outer
#print axioms Outer.Template.shorten
