import PolarTrim
import Reconstruction
open Polynomial Finset WeightedTables Reconstruction
open scoped Classical
noncomputable section
namespace Polar
variable {K V G : Type*} [Field K] [AddCommGroup V] [AddCommGroup G]
variable {d t p : ℕ}

/-- The long label has an additive encoding as a polynomial of
degree below d+2t. A family remembers extra measurements in G. -/
structure Family (K V G : Type*) [Field K] [AddCommGroup V] [AddCommGroup G] (d t : ℕ) where
  enc : V →+ K[X]
  inj : Function.Injective enc
  small : ∀ v, (enc v).natDegree < d+t+t
  tag : V →+ G

def cut (d t : ℕ) (a : K) (x : G × K[X]) : G × K[X] :=
  (x.1,Jet.trim d t a x.2)

namespace Family
variable (R : Family K V G d t)

def raw (a : K) (x : V) : G × K[X] := (R.tag x, Jet.trim (d+t) t a (R.enc x))

abbrev Label (a : K) := ↥(Set.range (R.raw a))

def see (a : K) (x : V) : R.Label a := ⟨R.raw a x,x,rfl⟩

instance finite_labels [Fintype V] (a : K) : Fintype (R.Label a) :=
  Fintype.ofFinite _

instance inhabited_labels (a : K) : Nonempty (R.Label a) := ⟨R.see a 0⟩

theorem onto {a : K} (x : R.Label a) : ∃ v, R.see a v = x := by
  obtain ⟨v,hv⟩ := x.property
  exact ⟨v,Subtype.ext hv⟩

theorem seen {a : K} {x y : V} :
    R.see a x = R.see a y ↔ R.tag x = R.tag y ∧
      Jet.trim (d+t) t a (R.enc x) = Jet.trim (d+t) t a (R.enc y) := by
  rw [Subtype.ext_iff]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem diff {a : K} {x y u v : V} (he : u-v = x-y) (h : R.see a x = R.see a y) :
    R.see a u = R.see a v := by
  obtain ⟨h1,h2⟩ := R.seen.mp h
  apply R.seen.mpr
  constructor
  · rw [← sub_eq_zero,← map_sub,he,map_sub,h1,sub_self]
  · rw [← sub_eq_zero,← Jet.trim_sub,← map_sub,he,map_sub,Jet.trim_sub,h2,sub_self]

def pair (i j : K) (x : R.Label i) : Set V :=
  {z | ∃ w, R.see i w = x ∧ R.see j w = R.see j z}

theorem swap (i j : K) (v : V) : R.pair i j (R.see i v) ⊆ R.pair j i (R.see j v) := by
  rintro z ⟨w,h1,h2⟩
  refine ⟨v-w+z,?_,?_⟩
  · exact R.diff (by abel) h2.symm
  · exact R.diff (by abel) h1.symm

theorem compatible (i j : K) (v : V) :
    R.pair i j (R.see i v) = R.pair j i (R.see j v) :=
  Set.Subset.antisymm (R.swap i j v) (R.swap j i v)

theorem lift_pair {i j : K} {x : R.Label i} {y : R.Label j}
    (he : R.pair i j x = R.pair j i y) : ∃ w, R.see i w = x ∧ R.see j w = y := by
  obtain ⟨v,rfl⟩ := R.onto y
  have h : v ∈ R.pair i j x := he.symm ▸ (show v ∈ R.pair j i (R.see j v) from ⟨v,rfl,rfl⟩)
  exact h

variable [CharP K p]

theorem divisible (hd : 0 < d) (hp : d+t+t ≤ p) {a : K} {x y : V}
    (h : R.see a x = R.see a y) : (X-C a)^(d+t) ∣ R.enc x - R.enc y := by
  apply (Jet.trim_zero (by omega) hp a
    ((natDegree_sub_le _ _).trans_lt (max_lt (R.small x) (R.small y)))).mp
  rw [Jet.trim_sub,(R.seen.mp h).2,sub_self]

theorem cut_same (hd : 0 < d) (hp : d+t+t ≤ p) (i : K) {j : K} {x y : V}
    (h : R.see j x = R.see j y) :
    cut d t j (R.raw i x) = cut d t j (R.raw i y) := by
  apply Prod.ext (R.seen.mp h).1
  have hf := Jet.trim_deg (d:=d+t) (by omega) i (R.small x)
  have hg := Jet.trim_deg (d:=d+t) (by omega) i (R.small y)
  change Jet.trim d t j _ = Jet.trim d t j _
  rw [← sub_eq_zero,← Jet.trim_sub]
  apply (Jet.trim_zero hd (show d+t ≤ p by omega) j
    ((natDegree_sub_le _ _).trans_lt (max_lt hf hg))).mpr
  rw [← Jet.trim_sub]
  exact Jet.trim_div _ _ _ _ (R.divisible hd hp h)

theorem pair_cut (hd : 0 < d) (hp : d+t+t ≤ p) (i j : K) {x y : R.Label i}
    (he : R.pair i j x = R.pair i j y) : cut d t j x.val = cut d t j y.val := by
  obtain ⟨v,rfl⟩ := R.onto y
  obtain ⟨u,rfl,hu⟩ := R.lift_pair (he.trans (R.compatible i j v))
  exact R.cut_same hd hp i hu

def two (d t : ℕ) (i j : K) (x : G × K[X]) := cut (d-t) t j (cut d t i x)

def triple (k i j : K) (x : R.Label k) : Set V :=
  {z | two d t i j x.val = two d t i j (R.raw k z)}

omit [CharP K p] in
theorem triple_cut (k i j : K) {x y : R.Label k} (h : R.triple k i j x = R.triple k i j y) :
    two d t i j x.val = two d t i j y.val := by
  obtain ⟨v,rfl⟩ := R.onto y
  have hmem : v ∈ R.triple k i j x := by
    rw [h]
    exact rfl
  exact hmem

theorem cut_second (ht : t < d) (hp : d+t+t ≤ p) (k i : K) {j : K} {x y : V}
    (h : R.see j x = R.see j y) :
    two d t i j (R.raw k x) = two d t i j (R.raw k y) := by
  have hd : 0 < d := by omega
  apply Prod.ext (R.seen.mp h).1
  have hs (v : V) : (Jet.trim d t i (Jet.trim (d+t) t k (R.enc v))).natDegree < d-t+t :=
    (Jet.trim_deg hd i (Jet.trim_deg (by omega) k (R.small v))).trans_le (by omega)
  change Jet.trim (d-t) t j _ = Jet.trim (d-t) t j _
  rw [← sub_eq_zero,← Jet.trim_sub]
  apply (Jet.trim_zero (by omega) (show d-t+t ≤ p by omega) j
    ((natDegree_sub_le _ _).trans_lt (max_lt (hs x) (hs y)))).mpr
  rw [← Jet.trim_sub,← Jet.trim_sub]
  apply Jet.trim_div
  rw [Nat.sub_add_cancel ht.le]
  exact Jet.trim_div _ _ _ _ (R.divisible hd hp h)

theorem unique (ht : t < d) (hp : d+t+t ≤ p) {k i j : K}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {u v z : V} (hu : R.see i u = R.see i z) (hv : R.see j v = R.see j z)
    (he : R.see k u = R.see k v) : u = z := by
  have hd : 0 < d := by omega
  have hc : (X-C k)^(d+t) ∣ (R.enc u - R.enc z) - (R.enc v - R.enc z) := by
    rw [sub_sub_sub_cancel_right]
    exact R.divisible hd hp he
  obtain ⟨hf,_⟩ := Jet.three_kernels ht.le hp hd hij hki.symm hkj.symm
    ((natDegree_sub_le _ _).trans_lt (max_lt (R.small u) (R.small z)))
    ((natDegree_sub_le _ _).trans_lt (max_lt (R.small v) (R.small z)))
    (R.divisible hd hp hu) (R.divisible hd hp hv) hc
  exact R.inj (sub_eq_zero.mp hf)

def cover (ht : t < d) (hp : d+t+t ≤ p) : Cover K V R.Label (Set V) where
  see := R.see
  pair := R.pair
  triple := R.triple
  consistent := R.compatible
  join := fun _ _ _ _ _ he => R.lift_pair he
  agree := by
    intro k i j hij hki hkj z x y hx hy
    obtain ⟨u,rfl,hu⟩ := R.lift_pair hx
    obtain ⟨v,rfl,hv⟩ := R.lift_pair hy
    have hc : two d t i j (R.raw k u) = two d t i j (R.raw k v) := by
      unfold two
      rw [R.cut_same (by omega) hp k hu]
      exact (R.cut_second ht hp k i hv).symm
    constructor
    · change {w | two d t i j (R.raw k u) = two d t i j (R.raw k w)} =
        {w | two d t i j (R.raw k v) = two d t i j (R.raw k w)}
      rw [hc]
    · intro he
      rw [R.unique ht hp hij hki hkj hu hv he]

end Family
end Polar

#print axioms Polar.Family.cover
