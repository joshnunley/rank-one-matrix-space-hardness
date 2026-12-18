import FiniteReduction
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer
namespace Parameters

def depth (a b : ℕ) := 6*(a*b+1)
def budget (a b p : ℕ) := p^(a*b)
def rate (b : ℕ) : ℝ := 1/(b:ℝ)^70
def tolerance (p : ℕ) : ℝ := 1/(p:ℝ)^8
def limit (p : ℕ) := p^4

variable {a b p h : ℕ}

theorem add_bound {x y i : ℕ} (hb : 2 ≤ b) (hx : x ≤ b^i) (hy : y ≤ b^i) :
    x+y ≤ b^(i+1) :=
  calc
    _ ≤ b^i+b^i := Nat.add_le_add hx hy
    _ = b^i*2 := by ring
    _ ≤ _ := by rw [pow_succ]; gcongr

theorem prod_bound {x y i j : ℕ} (hx : x ≤ b^i) (hy : y ≤ b^j) :
    x*y ≤ b^(i+j) := by rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem bases (hb : 100 ≤ b) (ha : a ≤ b) :
    depth a b ≤ b^3 ∧ Outer.degree b+1 ≤ b^3 ∧ arity (3*b) ≤ b^2 ∧
    128*(3*b) ≤ b^3 ∧ (3*b)*(3*b)+1 ≤ b^3 := by
  have h1 : 100*b^2 ≤ b^3 := by rw [pow_succ b 2,mul_comm 100]; gcongr
  have h2 : 100*b ≤ b^2 := by rw [sq]; gcongr
  have h3 := Nat.mul_le_mul_right b ha
  unfold depth Outer.degree arity
  constructor
  · nlinarith only [h1,h2,h3,hb]
  constructor
  · nlinarith only [h1,h2,hb]
  constructor
  · nlinarith only [h2,hb]
  constructor
  · nlinarith only [h1,h2,hb]
  nlinarith only [h1,h2,hb]

theorem lengths (hb : 100 ≤ b) (ha : a ≤ b) (hh : h = depth a b) :
    digitsWidth b h ≤ b^7 ∧ rowCount b ≤ b^5 ∧
    Outer.size b h ≤ b^15 ∧ imageWidth b h ≤ b^13 := by
  subst h
  obtain ⟨hd,hB,hs,_⟩ := bases hb ha
  have h2 : 2 ≤ b := by omega
  have h1 : 1 ≤ b^6 := Nat.one_le_pow 6 b (by omega)
  have hw : digitsWidth b (depth a b) ≤ b^7 :=
    add_bound h2 (prod_bound ((Nat.le_succ _).trans hB) hd) h1
  have hr : rowCount b ≤ b^5 := prod_bound hs hB
  refine ⟨hw,hr,prod_bound hs (prod_bound hB (prod_bound hB hw)),?_⟩
  have ht : (Outer.degree b+1)*depth a b ≤ b^7 :=
    (prod_bound hB hd).trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact prod_bound hs (prod_bound hB (add_bound h2 hw ht))

theorem scale_bound (hb : 100 ≤ b) : scale b ≤ b^3 := by
  obtain ⟨_,hB,_⟩ := bases hb (le_refl b)
  unfold Outer.degree at hB
  unfold scale
  nlinarith

theorem jet_bound (hb : 100 ≤ b) (ha : a ≤ b) (hh : h = depth a b) :
    Jet.bound (rowCount b * digitsWidth b h) h (b^40) ≤ b^56 := by
  obtain ⟨hd,_⟩ := bases hb ha
  obtain ⟨hw,hr,_⟩ := lengths hb ha hh
  subst h
  exact prod_bound (add_bound (by omega : 2 ≤ b)
    (Nat.one_le_pow 15 b (by omega)) (prod_bound hd (prod_bound hr hw))) le_rfl

end Parameters
end Outer
#print axioms Outer.Parameters.lengths
#print axioms Outer.Parameters.jet_bound
