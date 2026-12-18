import IncidenceBudget
open Finset WeightedTables Reconstruction Shortening TableCode
open scoped Classical BigOperators
noncomputable section
namespace Transport
variable {F A B I J : Type} [Field F] [Fintype A] [Fintype B]

abbrev Mark (x : A → F) := ↥(supp x)

def charge (f g : A → B) (x y : A → F) : ℝ :=
    (collisions f x).card + (collisions g y).card + (Δ (push f x) (push g y) : ℝ)

theorem wire_match (f g : A → B) (x y : A → F) :
    ∃ c : Connection (Mark x) (Mark y),
      (∀ a b, c.down.run a = some b → f a.val = g b.val ∧ x a.val = y b.val) ∧
      c.down.loss ≤ charge f g x y ∧ c.up.loss ≤ charge f g x y := by
  obtain ⟨e,he⟩ := partial_matching f g x y
  let a : ↥(matched f g x y) ↪ Mark x :=
    ⟨fun t => ⟨t.val,matched_subset f g x y t.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : Mark x => z.val) h)⟩
  let b : ↥(matched f g x y) ↪ Mark y :=
    ⟨fun t => ⟨(e t).val,matched_subset g f y x (e t).property⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun z : Mark y => z.val) h))⟩
  have rev (z : Mark x) (w : Mark y) :
      (graph a b).run z = some w ↔ (graph b a).run w = some z := by
    rw [graph_iff,graph_iff]
    exact ⟨fun ⟨t,h,k⟩ => ⟨t,k,h⟩,fun ⟨t,h,k⟩ => ⟨t,k,h⟩⟩
  refine ⟨⟨graph a b,graph b a,rev⟩,?_,?_,?_⟩
  · intro z w hw
    obtain ⟨t,rfl,rfl⟩ := (graph_iff a b z w).mp hw
    exact ⟨(he t).1.symm,(he t).2.symm⟩
  · have ht := graph_loss a b
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (matching_bound f g x y)
    simp only [Mark,Fintype.card_coe,Nat.cast_add] at hh ht
    change (graph a b).loss ≤ _
    unfold charge
    linarith only [hh,ht]
  have ht := graph_loss b a
  have hc := Fintype.card_congr e
  simp only [Fintype.card_coe] at hc
  have h := matching_bound g f y x
  rw [← hc] at h
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  simp only [Mark,Fintype.card_coe,Nat.cast_add] at hh ht
  change (graph b a).loss ≤ _
  have hd : (Δ (push g y) (push f x) : ℝ) = Δ (push f x) (push g y) :=
    Shortening.symm _ _
  unfold charge
  linarith only [hh,ht,hd]

def wire (f g : A → B) (x y : A → F) := Classical.choose (wire_match f g x y)

theorem wired_eq {f g : A → B} {x y : A → F} {a : Mark x} {b : Mark y}
    (h : (wire f g x y).down.run a = some b) : f a.val = g b.val :=
  ((Classical.choose_spec (wire_match f g x y)).1 a b h).1

omit [Fintype B] in
theorem no_collisions (g : A → B) (y : A → F) (hg : Set.InjOn g ↑(supp y)) :
    collisions g y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hs,hn⟩ := mem_sdiff.mp ha
  exact hn (mem_filter.mpr ⟨hs,fun _ hu he => hg hu hs he⟩)

theorem point_size {f g : A → B} {x y : A → F} {e : ℝ}
    (hg : Set.InjOn g ↑(supp y)) (he : Shortening.dist (push f x) (push g y) ≤ e) :
    (Fintype.card (Mark y) : ℝ) ≤ Fintype.card (Mark x) + e := by
  have hs := survivors g y
  rw [no_collisions g y hg,card_empty,add_zero] at hs
  simp only [Mark,Fintype.card_coe]
  exact (Nat.cast_le.mpr hs).trans (one_line f x (push g y) he)

variable {T : Type} [Fintype T] [Nonempty T] {a e : ℝ}

/-- Output comparison is sufficient even when the child's full wire
vector has no inverse on invalid inputs. -/
theorem wire_loss (f g : T → A → B) (x : A → F) (y : T → A → F)
    (hg : ∀ t, Set.InjOn (g t) ↑(supp (y t)))
    (he : ∀ t, Shortening.dist (push (f t) x) (push (g t) (y t)) ≤ e)
    (hc : (𝔼 t, ((collisions (f t) x).card : ℝ)) + e ≤ a) :
    (𝔼 t, (wire (f t) (g t) x (y t)).down.loss) ≤ a ∧
    (𝔼 t, (wire (f t) (g t) x (y t)).up.loss) ≤ a := by
  have hm : (𝔼 t, charge (f t) (g t) x (y t)) ≤ a := by
    simp only [charge,fun t => no_collisions (g t) (y t) (hg t),card_empty,
      Nat.cast_zero,add_zero,expect_add_distrib]
    exact (add_le_add le_rfl (expect_le univ_nonempty fun t _ => he t)).trans hc
  exact ⟨(expect_le_expect fun t _ => (Classical.choose_spec (wire_match (f t) (g t) x (y t))).2.1).trans hm,
    (expect_le_expect fun t _ => (Classical.choose_spec (wire_match (f t) (g t) x (y t))).2.2).trans hm⟩

end Transport
#print axioms Transport.point_size
#print axioms Transport.wire_loss
