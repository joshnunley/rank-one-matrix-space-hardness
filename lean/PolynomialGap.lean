import UniformSize
open AxisFit Transport Shortening TableCode DistanceRank Filter
open scoped Classical
noncomputable section
namespace Outer.Parameters
variable {a b p h q u c : ℕ}

variable {Q : Type} [Field Q] {S : Stage Q} {P : Prop} {ε : ℝ}

def DistanceGap {F : Type} [Field F] {n : ℕ}
    (D : Submodule F (Word F n)) (t : ℕ) (ε : ℝ) (P : Prop) :=
  (P → ∃ v ∈ D, v ≠ 0 ∧ wt v ≤ t) ∧
  (¬ P → ∀ v ∈ D, v ≠ 0 → (t:ℝ)*(n:ℝ)^(1-ε/2) < (wt v:ℝ))

theorem from_distance {F : Type} [Field F] {n t d : ℕ} {D : Submodule F (Word F n)}
    (hn : 0 < n) (hd : 2*(d:ℝ) ≤ (n:ℝ)^(ε/2)) (h : DistanceGap D t ε P)
    (L : Submodule F (Square F n)) (hL : Transfers D t d L) : Separates L ε P := by
  refine ⟨fun hp => (transfer_gap (k:=0) hL).1 (h.1 hp),?_⟩
  intro hp X hx hne
  obtain ⟨v,hv,hv0,hw⟩ := hL.2 X hx hne
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_contra! hr
  apply (h.2 hp v hv hv0).not_ge
  calc
    (wt v:ℝ) ≤ 2*(d:ℝ)*t*X.rank := by exact_mod_cast hw
    _ ≤ (n:ℝ)^(ε/2)*t*(n:ℝ)^(1-ε) := by gcongr
    _ = (t:ℝ)*(n:ℝ)^(1-ε/2) := by
      rw [show 1-ε/2 = ε/2+(1-ε) by ring,Real.rpow_add hn']
      ring

def RankAndDistance (S : Stage Q) (ε : ℝ) (P : Prop) :=
  ∀ (F : Type) [Field F] (e : S.I × S.V ≃ Fin (Entries S)),
    DistanceGap (code F e S.checks) S.tables ε P ∧
    (Finite F → let d := Nat.clog (Nat.card F) (Entries S*Entries S+1)
      (∃ L, Transfers (code F e S.checks) S.tables d L) ∧
      ∀ L, Transfers (code F e S.checks) S.tables d L → Separates L ε P)

theorem Sized.conclusion (h : Sized S a b p P) (hp : 100 ≤ p) (hu : ε < 1)
    (ha : 40 ≤ (a:ℝ)*ε) (hn : 0 < Entries S)
    (hd : ∀ k : ℕ, 1 < k →
      2*(Nat.clog k (Entries S*Entries S+1):ℝ) ≤ (Entries S:ℝ)^(ε/2)) :
    RankAndDistance S ε P := by
  intro F f e
  have hc := cap_exponent hu ha hp (S.tables_le.trans h.count) h.length
  have hdist : DistanceGap (code F e S.checks) S.tables ε P := h.works F _ e _ hc
  refine ⟨hdist,?_⟩
  intro hf d
  have ht : 0 < S.tables := Fintype.card_pos
  exact ⟨finite_transfer _ hn ht,from_distance hn (hd _ Finite.one_lt_card) hdist⟩

/-- Parameters can be fixed from the variable bound before seeing
the clauses. The same checks work for every coefficient field.
This theorem controls output size. Bit costs require an implementation. -/
theorem polynomial_gap (he : 0 < ε) (hu : ε < 1) :
    ∃ a K : ℕ, 40 ≤ (a:ℝ)*ε ∧ ∀ s : ℕ, ∃ u b p q : ℕ, ∃ _inst : Fact q.Prime,
      Scale a b p q u ∧ s ≤ b^b ∧ p^((a+14)*b) ≤ (K+s)^(8*161*(a+14)) ∧
      ∀ (I : Type) [Fintype I], Fintype.card I ≤ s → ∀ C : ClauseSet I,
        ∃ S : Stage (ZMod q), Sized S a b p (∃ x, Satisfies C x) ∧
          s ≤ Entries S ∧ Entries S ≤ (K+s)^(8*161*(a+14)) ∧
          S.count ≤ (K+s)^(8*161*(a+14)) ∧ RankAndDistance S ε (∃ x, Satisfies C x) := by
  obtain ⟨a,ha,ha'⟩ := exponent he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (absorb_log (show 0 < ε/2 by linarith))
  obtain ⟨K,hK⟩ := scales ha M
  refine ⟨a,K,ha',?_⟩
  intro s
  obtain ⟨u,b,p,q,h,hm,hs,hp⟩ := hK s
  let : Fact q.Prime := ⟨h.second⟩
  refine ⟨u,b,p,q,inferInstance,h,hs,hp,?_⟩
  intro I fi hI C
  obtain ⟨S,hS⟩ := h.system C (hI.trans hs)
  obtain ⟨hb,hbp,_,_,hx⟩ := h.basic
  have hp0 : 100 ≤ p := by omega
  obtain ⟨hB,hc⟩ := hS.bounds hp0
  have h0 : S.tables ≤ Entries S := by
    rw [Entries,S.entries]
    exact Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos _)
  exact ⟨S,hS,hs.trans (hx.trans (hS.lower.trans h0)),hS.length.trans hp,hc.trans hp,
    hS.conclusion hp0 hu ha' (by omega) (hM _ (hm.trans hB))⟩

end Outer.Parameters
#print axioms Outer.Parameters.from_distance
#print axioms Outer.Parameters.polynomial_gap
