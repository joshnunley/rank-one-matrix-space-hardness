import FieldScales
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

theorem loss_pos (hp : 100 ≤ p) (u : ℕ) : 0 ≤ loss u p := by
  unfold loss
  positivity

theorem loss_small (hp : 100 ≤ p) (hu : 10 ≤ u^3) : loss u p ≤ 1/10 := by
  unfold loss
  apply one_div_le_one_div_of_le (by norm_num)
  have h : 10 ≤ p^(u^3) :=
    (show 10 ≤ p^1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact_mod_cast h

theorem jet_small {d t : ℕ} (H : Large a u c) (hp : 100 ≤ p) (hq : p^c < q)
    (hd : d+t+t ≤ limit p) :
    2 * Jet.bound (d+t+t) (d+t) (p^cut c u) * p^(u^3) < q := by
  have h2 : 2 ≤ p^1 := by rw [pow_one]; omega
  have h1 := Nat.one_le_pow 8 p (by omega)
  have hh : d+t ≤ p^4 := (Nat.le_add_right _ _).trans hd
  have ht : (1+(d+t)*(d+t+t)) ≤ p^9 :=
    add_bound (by omega) h1 (prod_bound hh hd)
  unfold Jet.bound
  refine lt_of_le_of_lt (prod_bound (prod_bound h2 (prod_bound ht (le_refl (p^cut c u))))
    (le_refl (p^(u^3)))) ?_
  have := H.cut_bounds.1
  have := H.size_q
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans_lt hq

theorem interpolation {d t : ℕ} (H : Large a u c) (hp : 100 ≤ p) (hq : q ≤ p^(c+1))
    (hb : b = c^2) (hd : (a+2)*c ≤ d-t) :
    2 * budget a b p * q < (p^cut c u+1)^(d-t+1) := by
  unfold budget
  calc
    _ ≤ p^1 * p^(a*b) * p^(c+1) := by
      have : 2 ≤ p^1 := by rw [pow_one]; omega
      gcongr
    _ = p^(1+a*b+(c+1)) := by simp only [pow_add]
    _ < p^(cut c u*((a+2)*c)) := Nat.pow_lt_pow_right (by omega) (H.capacity hb)
    _ = (p^cut c u)^((a+2)*c) := pow_mul _ _ _
    _ ≤ _ := by gcongr <;> omega

theorem all_rooms (Q : Type) [Fintype Q] (hQ : Fintype.card Q = q)
    (H : Large a u c) (hp : 100 ≤ p) (hq : p^c < q) (hq' : q ≤ p^(c+1))
    (hb : b = c^2) :
    Available Q q (budget a b p) (limit p) a c (loss u p) := by
  intro d t hd ht ht' hdt
  have hc := H.size_q
  have hh := jet_small H hp hq hd
  have hq0 : limit p ≤ q := (Nat.pow_le_pow_right (by omega) (show 4 ≤ c by omega)).trans hq.le
  have hcut := H.cut_bounds
  refine ⟨ht,ht',hd.trans hq0,loss_small hp hc.2.2.2.1,p^cut c u,by positivity,
    (Nat.pow_le_pow_right (by omega) hcut.2.2.le).trans_lt hq,?_,?_,?_⟩
  · rw [hQ]
    exact interpolation H hp hq' hb hdt
  · rw [hQ]
    apply lt_of_le_of_lt _ hh
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [hQ,loss,one_div,inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast hh.le

end Outer.Parameters
#print axioms Outer.Parameters.all_rooms
