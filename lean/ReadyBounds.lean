import ProgramBounds
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

theorem interp_space (hb : 100 ≤ b) (hp : p ≤ b^161) (hh : h = depth a b) :
    budget a b p * p < (b^40+1)^(h+1) := by
  unfold budget
  rw [← pow_succ]
  calc
    _ ≤ (b^161)^(a*b+1) := Nat.pow_le_pow_left hp _
    _ < (b^40)^(h+1) := by
      rw [← pow_mul,← pow_mul]
      apply Nat.pow_lt_pow_right (by omega)
      unfold depth at hh
      omega
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) _

theorem collision_rate {m J : ℕ} (hb : 100 ≤ b) (hp : b^160 < p)
    (hm : m ≤ b^3) (hj : J ≤ b^56) :
    2 * (m * (J:ℝ)) ≤ rate b * p := by
  have he : 2 * (m*J)*b^70 ≤ p := by
    have h2 : 2 ≤ b^1 := by simp; omega
    exact (prod_bound (prod_bound h2 (prod_bound hm hj)) (le_refl (b^70))).trans
      (under hb hp (by decide)).le
  unfold rate
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast he

theorem prepare (T : Type) [Fintype T] (hc : Fintype.card T = p)
    (hb : 100 ≤ b) (ha : a ≤ b) (hp : b^160 < p) (hp' : p ≤ b^161) :
    Ready T b (depth a b) p (b^40) (budget a b p) (rate b) (tolerance p) := by
  have h0 := smaller hb hp
  obtain ⟨hd,hB,_,hn,_⟩ := bases hb ha
  obtain ⟨hw,hr,_⟩ := lengths hb ha rfl
  have hj := jet_bound hb ha rfl
  obtain ⟨_,hN,_⟩ := program_size hb ha rfl hp
  have he := error_terms hb hp hN
  refine ⟨by omega,by unfold depth; omega,by omega,?_,?_,?_,?_,
    by unfold rate; positivity,by unfold tolerance; positivity,by rw [hc]; exact he.1,
    by rw [hc]; exact he.2⟩
  · rw [hc]
    have h4 : 4 ≤ b^1 := by simp; omega
    exact (prod_bound h4 hw).trans_lt (under hb hp (by decide))
  · rw [hc]
    exact (hB.trans_lt (under hb hp (by decide))).le
  · rw [hc,sq]
    exact ((prod_bound hn (prod_bound hB hB)).trans_lt (under hb hp (by decide))).le
  refine ⟨?_,((prod_bound hr hw).trans_lt (under hb hp (by decide))).le,
    hd.trans_lt (under hb hp (by decide)),under hb hp (by decide),?_,?_,?_⟩
  · unfold rowCount arity
    positivity
  · rw [hc]
    exact interp_space hb hp' rfl
  · rw [hc]
    exact hj.trans_lt (under hb hp (by decide))
  · rw [hc]
    exact collision_rate hb hp hB hj

end Outer.Parameters
#print axioms Outer.Parameters.prepare
