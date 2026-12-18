import UBlueprint
import UObserve
import UFactorCan
import UMain

namespace HardRank
noncomputable section
open Shortening

def Numbering.unit : Numbering Unit := ⟨1,finOneEquiv.symm⟩

def optEquiv (I : Type) : Option I ≃ Unit ⊕ I where
  toFun
    | none => Sum.inl ()
    | some i => Sum.inr i
  invFun
    | .inl _ => none
    | .inr i => some i
  left_inv := by intro i; cases i <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def Numbering.opt {I : Type} (i : Numbering I) := (Numbering.unit.sum i).via (optEquiv I)

namespace Deck
variable {K : Type} [Field K] (D : Deck K) (r : Numbering K)

abbrev Nodes := Node D.S.I D.S.J D.S.P D.d
abbrev Links := LinkId D.S.J D.S.P D.d

def nodes : Numbering D.Nodes :=
  (D.sites.sum D.gates).sum (D.edges.prod (Numbering.bool.prod
    ((Numbering.fin (D.d+1)).sum (Numbering.fin D.d))))

def links : Numbering D.Links :=
  (D.gates.sum D.edges).sum (D.edges.prod (Numbering.bool.prod
    ((Numbering.fin D.d).prod Numbering.bool).opt))

def plan : Plan D.S.code D.d where
  embed := LinearMap.pi fun _ => LinearMap.id
  take := LinearMap.proj 0
  cancel := fun _ => rfl
  tag := D.tag
  guard := D.guard
  test := D.exactTest
  seq j b := Factor.steps D.coord (D.S.code.output j b)
  last j b := Factor.last D.coord (D.S.code.output j b)

variable {d t : ℕ} (O : Observation K D.S.V (Arr K (d+t)) d t)

def pairing : Split.Comparisons D.plan.net O := fun n i j =>
  compare D.coord (joinCoord K (d+t) 4)
    (O.read (D.plan.net.tag n) i) (O.read (D.plan.net.tag n) j)

def newTag (p : Network.Guard K D.Nodes) :
    Arr K (d+t) × Tag K →ₗ[K] Tag K :=
  if p.2 then LinearMap.snd K _ _ else
    padCheck D.coord (LinearEquiv.refl K _) (O.see p.1.2) (D.plan.net.tag p.1.1)

def newGuard (p : Network.Guard K D.Nodes) (z : Tag K) : Prop :=
  if p.2 then D.plan.net.guard p.1.1 z else
    padImage D.coord (LinearEquiv.refl K _) (O.see p.1.2)
      (LinearEquiv.refl K (Tag K)) (D.plan.net.tag p.1.1) z = 0

theorem newTest (p : Network.Guard K D.Nodes) :
    (Split.program D.plan.net O (D.pairing O)).test p =
      fun v => D.newGuard O p (D.newTag O p v) := by
  rcases p with ⟨⟨n,i⟩,b⟩
  cases b
  · funext v
    apply propext
    change v ∈ Set.range (O.pad (D.plan.net.tag n) i) ↔ _
    rw [Observation.pad_range]
    exact pad_ok D.coord (LinearEquiv.refl K _) (O.see i)
      (LinearEquiv.refl K _) (D.plan.net.tag n) (O.onto i) v
  · rfl

variable [Fintype K]

/-- Same nodes, links, observation and layout as Stage.build. Replace its
    implicit comparison choice and give every predicate its own algorithm. -/
def build : Deck K where
  S := { D.S.build D.plan O with code := Split.program D.plan.net O (D.pairing O) }
  sites := D.nodes.prod r
  edges := (D.nodes.prod (r.prod r)).sum (D.links.prod r)
  gates := (D.nodes.prod r).prod Numbering.bool
  d := d+t+4
  coord := joinCoord K (d+t) 4
  tag := D.newTag O
  guard := D.newGuard O
  exactTest := D.newTest O

theorem build_ok {q L cap : ℕ} [CharP K q] {μ : ℝ} (hL : D.d ≤ L) (hr : Room K q d t cap μ) :
    let Y := D.build r O
    Y.d = d+t+4 ∧ D.S.tables ≤ Y.S.tables ∧
    Y.S.count ≤ growth (Fintype.card K) L * D.S.count ∧
    Stage.Replace L cap μ Y.S D.S := by
  refine ⟨rfl,D.S.build_tables D.plan O,(D.S.build_size D.plan O).trans ?_,?_⟩
  · unfold growth; gcongr
  · have hl : 2*D.d+2 ≤ lengthBound L := by unfold lengthBound; omega
    exact Split.replace O (D.pairing O) (D.plan.blueprint hl) hr

end Deck

def concrete {K : Type} [Field K] [Fintype K] (r : Numbering K) (q : ℕ) [CharP K q] :
    Rule K q where
  step D d t :=
    if h : D.d = d+t+t ∧ 0 < d ∧ d+t+t ≤ q then
      D.build r (D.observe h.1 h.2.1 h.2.2) else D
  correct := by
    intro D d t L cap μ e hL hr
    have hd := Nat.zero_lt_of_lt hr.depth
    rw [dif_pos (show D.d = d+t+t ∧ 0 < d ∧ d+t+t ≤ q from ⟨e,hd,hr.degree⟩)]
    exact D.build_ok r _ hL hr

end
end HardRank
#print axioms HardRank.Deck.newTest
#print axioms HardRank.concrete
