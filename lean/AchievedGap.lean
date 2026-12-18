import RoundCost
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

theorem cap_exponent {n S : ℕ} {ε : ℝ} (hu : ε < 1) (ha : 40 ≤ (a:ℝ)*ε)
    (hp : 100 ≤ p) (hS : S ≤ p^(5*b)) (hn : n ≤ p^((a+14)*b)) :
    (S:ℝ)*(n:ℝ)^(1-ε/2) ≤ budget a b p := by
  have he : 0 < ε := by
    by_contra! he
    linarith only [ha,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) a) he]
  have h1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hh : (5*b:ℕ) + ((a+14)*b:ℕ)*(1-ε/2) ≤ (↑(a*b:ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) b),
      mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) b),Nat.cast_nonneg (α:=ℝ) b]
  unfold budget
  calc
    _ ≤ ((p^(5*b):ℕ):ℝ)*((p^((a+14)*b):ℕ):ℝ)^(1-ε/2) := by
      gcongr
      linarith
    _ = (p:ℝ)^(↑(5*b:ℕ) + ↑((a+14)*b:ℕ)*(1-ε/2)) := by
      rw [Real.rpow_add (by positivity),Real.rpow_natCast,Real.rpow_natCast_mul (by positivity),
        Nat.cast_pow,Nat.cast_pow]
    _ ≤ _ := by
      rw [Nat.cast_pow,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1.le hh

def Entries {Q : Type} [Field Q] (H : Stage Q) := Fintype.card (H.I × H.V)

structure Sized {Q : Type} [Field Q] (H : Stage Q) (a b p : ℕ) (P : Prop) : Prop where
  lower : p^(3*b) ≤ H.tables
  count : H.count ≤ p^(5*b)
  length : Entries H ≤ p^((a+14)*b)
  works : Gap H (budget a b p) P

theorem achieve {T : Type} [Field T] [Fintype T] [CharP T p]
    (Q : Type) [Field Q] [Fintype Q] [CharP Q q] (ht : Fintype.card T = p)
    (hQ : Fintype.card Q = q) (H : Large a u c) (hb : b = c^2)
    (hp : b^160 < p) (hp' : p ≤ b^161) (hq : p^c < q) (hq' : q ≤ p^(c+1))
    {I : Type} [Fintype I] (C : ClauseSet I) (hi : Fintype.card I ≤ b^b) :
    ∃ S : Stage Q, Sized S a b p (∃ x, Satisfies C x) := by
  obtain ⟨hb0,ha⟩ := H.b_sizes hb
  have hbp := smaller hb0 hp
  have hp0 : 100 ≤ p := by omega
  have hpc : p ≤ p^c := by
    have := H.size_q
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ c by omega)
  have hfields : Fintype.card T ≤ Fintype.card Q := by rw [ht,hQ]; omega
  have ready := prepare T ht hb0 ha hp hp'
  have rooms := all_rooms Q hQ H hp0 hq hq' hb
  have start := (program_size hb0 ha rfl hp).1
  obtain ⟨hl,hr⟩ := H.rounds hb hp'
  obtain ⟨m,r,hm,hr',s⟩ := schedule_log H.pos H.size_q.1 rooms _ _ start (start.trans hl)
  have schedule : Schedule Q q (budget a b p) (limit p) (loss u p)
      (initial b (depth a b) (Fintype.card T)) m r := by rw [ht]; exact s
  have hrr := hr'.trans hr
  obtain ⟨S,hw,ht',hc,hgap⟩ := finite_gap Q C hi hfields ready schedule
    (loss_pos hp0 u) (error_budget H hp0 hrr)
  rw [ht] at ht'
  rw [hQ,ht] at hc
  refine ⟨S,ht',hc.trans (total_cost H hb hp hq' hrr),?_,hgap⟩
  rw [Entries,S.entries,hQ,hw]
  exact entries_bound H hb hp hq' hrr hm (S.tables_le.trans hc)

end Outer.Parameters
#print axioms Outer.Parameters.cap_exponent
#print axioms Outer.Parameters.achieve
