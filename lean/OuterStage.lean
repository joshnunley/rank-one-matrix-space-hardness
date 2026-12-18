import CompiledStage
open AxisFit Transport Shortening TableCode Polynomial Module CrossField
open scoped Classical
noncomputable section
namespace Outer
def imageWidth (b h : ℕ) :=
  arity (3*b)*((degree b+1)*(digitsWidth b h + (degree b+1)*h))
def initial (b h p : ℕ) :=
  slots (2*p+1) (imageWidth b h) (tests b h p) (size b h)
def checksPerSite (b h p : ℕ) := initial b h p + tests b h p
def gross (b h p : ℕ) := ((3*b)*(3*b)+1)*(2+checksPerSite b h p)*p^(3*b)

variable {T Q I : Type} [Field T] [Field Q] [Fintype T] [Fintype I] {b h p : ℕ}

omit [Field T] in
theorem address_exists (hp : b ≤ Fintype.card T) (hi : Fintype.card I ≤ b^b) :
    Nonempty (Address T I b) := by
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin b) ≤ Fintype.card T by simpa using hp)
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin b → Fin b) by simpa [Fintype.card_fun] using hi)
  exact ⟨⟨s,w,Fintype.equivOfCardEq (by simp)⟩⟩

abbrev View (T : Type) := Option (Bool × T)

def fetch (b h : ℕ) : View T → Array T b h →ₗ[T] Image T b h
  | none => input h
  | some (c,t) => output h c t

namespace Address
variable (E : Address T I b) (C : ClauseSet I)
  (hp : 4 * digitsWidth b h < Fintype.card T) (e : T ↪ Q)

def build : Data (E.system C h hp) e (View T) (Outer.size b h) (imageWidth b h) where
  b := (finBasis T _).reindex (finCongr (show finrank T (Array T b h) = _ from label_dim))
  u := (finBasis T _).reindex (finCongr (show finrank T (Image T b h) = _ from output_dim))
  pull := fetch b h
  which j c := if c then none else some (decide (j.1.2 ≤ j.1.1),coord (3*b) j.1.2 j.2)
  realizes := by intro j c; cases c <;> rfl
  default := none

variable [Fintype Q]

theorem numbers :
    let H := (E.build C hp e).stage
    H.width = initial b h (Fintype.card T) ∧
    (Fintype.card T)^(3*b) ≤ H.tables ∧ H.count ≤ gross b h (Fintype.card T) ∧
    Bounded H.checks (checksPerSite b h (Fintype.card T)) := by
  intro H
  have hv : Fintype.card (View T) = 2*Fintype.card T+1 := by simp [View]
  have h1 := (E.build C hp e).width
  have h2 := (E.build C hp e).count
  have h3 := (E.build C hp e).bounded
  rw [hv] at h1 h2 h3
  have hh := table_count (T:=T) (n:=3*b)
  refine ⟨h1,hh.1,?_,h3⟩
  unfold H
  rw [h2,edge_count]
  let P := (Fintype.card T)^(3*b)
  let S := (3*b)*(3*b)+1
  let N := checksPerSite b h (Fintype.card T)
  change Fintype.card (Site T (3*b)) + (3*b)*(3*b)*P + Fintype.card (Site T (3*b))*N ≤ S*(2+N)*P
  calc
    _ ≤ S*P + S*P + S*P*N := Nat.add_le_add
      (Nat.add_le_add hh.2 (Nat.mul_le_mul_right _ (Nat.le_succ _))) (Nat.mul_le_mul_right _ hh.2)
    _ = _ := by ring

theorem admits (hb : 0 < b) (hh : 0 < h) (hs : degree b+1 ≤ Fintype.card T)
    (hx : ∃ x, Satisfies C x) : ∃ a, Consistent (E.build C hp e).stage.checks a := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨W⟩ := E.witness C hb hx
  exact ⟨_,(E.build C hp e).transfer.consistent _ (W.consistent hh hs hp)⟩

end Address
end Outer
#print axioms Outer.Address.numbers
#print axioms Outer.Address.admits
