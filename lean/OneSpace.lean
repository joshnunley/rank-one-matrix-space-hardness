import ColumnMasks
open Module Finset TableCode Shortening Transport AxisFit DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer
variable {T Q F E I : Type} [Field T] [Field Q] [Field F] [Field E] [Fintype I]
  {n t : ℕ}
open Parameters

theorem universal_transfer [Finite F] (code : Submodule F (Word F n))
    (hn : 0 < n) (hT : 0 < t) :
    ∃ L, ∀ P : Fin n → Prop, Transfers (keep code P) t (Nat.clog (Nat.card F) (n*n+1)) (columns L P) := by
  let D := Nat.clog (Nat.card F) (n*n+1)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hD : 0 < D := Nat.clog_pos hq (by nlinarith)
  let : NeZero D := ⟨hD.ne'⟩
  obtain ⟨p, hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let K := FiniteField.Extension F p D
  have hd : finrank F K = D := FiniteField.finrank_extension F p D
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hsize : n*n ≤ orderOf g := by
    rw [hg, Nat.card_units]
    change n*n ≤ Nat.card (FiniteField.Extension F p D) - 1
    rw [FiniteField.natCard_extension]
    have he : n*n+1 ≤ (Nat.card F)^D := Nat.le_pow_clog hq _
    omega
  have ho : ∀ i < n*n, ∀ j < n*n, (g : K)^i = (g : K)^j → i = j := by
    intro i hi j hj he
    apply pow_injOn_Iio_orderOf (x := g) (hi.trans_le hsize) (hj.trans_le hsize)
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using he)
  let b := (n-1)/(finrank F K*t)
  refine ⟨space code (g : K) b, ?_⟩
  intro P
  rw [columns_eq]
  have h := reduction (keep code P) (g : K) g.ne_zero hn hT (b := b) rfl ho
  rw [hd] at h
  exact h

/-- The same mask works for codes over any field, and for rank
over each fixed finite field. -/
def Universal (R : Fin n → Test T I) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ (F : Type) [Field F], ∃ D : Submodule F (Word F n),
    (∀ C : ClauseSet I,
      DistanceGap (keep D (fun i => (R i).pass C)) t ε (∃ x, Satisfies C x)) ∧
    (Finite F → ∃ L : Submodule F (Square F n), ∀ C : ClauseSet I,
      Separates (columns L (fun i => (R i).pass C)) ε (∃ x, Satisfies C x))

theorem one_space {ε : ℝ} (H : Template T I Q) (e : H.shape.I × H.shape.V ≃ Fin n)
    (hs : H.Single) (hn : 0 < n)
    (hd : ∀ k : ℕ, 1 < k → 2*(Nat.clog k (n*n+1):ℝ) ≤ (n:ℝ)^(ε/2))
    (h : ∀ C : ClauseSet I, ∀ (F : Type) [Field F],
      DistanceGap (code F e (H.stage C).checks) H.shape.tables ε (∃ x, Satisfies C x)) :
    ∃ R : Fin n → Test T I, Universal R H.shape.tables ε := by
  obtain ⟨R,hR⟩ := H.mask hs e
  refine ⟨R,?_⟩
  intro F f
  let D := code F e H.fixedChecks
  have hg (C : ClauseSet I) : DistanceGap (keep D (fun i => (R i).pass C))
      H.shape.tables ε (∃ x, Satisfies C x) := by
    rw [← hR C F]
    exact h C F
  refine ⟨D,hg,?_⟩
  intro hf
  obtain ⟨L,hL⟩ := universal_transfer D hn (show 0 < H.shape.tables from Fintype.card_pos)
  exact ⟨L,fun C => from_distance hn (hd _ Finite.one_lt_card) (hg C) _ (hL _)⟩

/-- One prime, one list of modular tests and one ambient space over
each finite field, fixed before the formula. Clause bits only select
columns to set to zero. -/
theorem universal_columns {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ K d : ℕ, ∀ s : ℕ, ∃ n p t : ℕ, ∃ _inst : Fact p.Prime,
      s ≤ n ∧ n ≤ (K+s)^d ∧ p ≤ n ∧ 0 < t ∧ t ≤ n ∧
      ∃ R : Fin n → Test (ZMod p) (Fin s), Universal R t ε := by
  obtain ⟨a,ha,ha'⟩ := exponent he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (absorb_log (show 0 < ε/2 by linarith))
  obtain ⟨K,hK⟩ := scales ha M
  refine ⟨K,8*161*(a+14),?_⟩
  intro s
  obtain ⟨u,b,p,q,h,hm,hs,hp⟩ := hK s
  let : Fact p.Prime := ⟨h.first⟩
  let : Fact q.Prime := ⟨h.second⟩
  obtain ⟨S,hg,hS⟩ := h.common (I:=Fin s) (by simpa using hs)
  obtain ⟨hb,hbp,_,_,hx⟩ := h.basic
  have hp0 : 100 ≤ p := by omega
  let n := Entries S.shape
  have h0 : S.shape.tables ≤ n := by
    rw [show n = Fintype.card (S.shape.I × S.shape.V) by rfl,S.shape.entries]
    exact Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos _)
  have ht : 0 < S.shape.tables := Fintype.card_pos
  have hl : p^(3*b) ≤ S.shape.tables := (hS (blank _)).lower
  have hn : p ≤ n := (Nat.le_self_pow (show 3*b ≠ 0 by omega) _).trans (hl.trans h0)
  have hd := hM n (by omega)
  let e := Fintype.equivFin (S.shape.I × S.shape.V)
  refine ⟨n,p,S.shape.tables,inferInstance,hs.trans (hx.trans (hl.trans h0)),
    (hS (blank _)).length.trans hp,hn,ht,h0,one_space S e hg (by omega) hd ?_⟩
  intro C F f
  exact ((hS C).conclusion hp0 hu ha' (show 0 < n by omega) hd F e).1

end Outer
#print axioms Outer.universal_transfer
#print axioms Outer.universal_columns
