import UNat

namespace HardRank
variable {X Y : Type} {A : View X} {B : View Y} {u : Y → X}
    {P Q : X → Prop} {f g n : X → Nat}

/-- Computational tests do not receive any decidability instances as inputs. -/
def Test (A : View X) (P : X → Prop) :=
  ∃ a : X → Bool, BitCan A a ∧ ∀ x, a x = true ↔ P x

theorem BitCan.test {a : X → Bool} (ha : BitCan A a) : Test A (fun x => a x = true) :=
  ⟨a,ha,fun _ => Iff.rfl⟩

namespace Test

theorem pull (hp : Test A P) (v : Access A B u) : Test B (fun y => P (u y)) := by
  obtain ⟨a,ha,h⟩ := hp
  exact ⟨_,ha.pull v,fun y => h (u y)⟩

theorem cong (hp : Test A P) (h : ∀ x, P x ↔ Q x) : Test A Q := by
  obtain ⟨a,ha,h'⟩ := hp
  exact ⟨a,ha,fun x => (h' x).trans (h x)⟩

theorem decide (h : Test A P) [d : DecidablePred P] :
    BitCan A (fun x => @Decidable.decide (P x) (d x)) := by
  obtain ⟨a,ha,t⟩ := h
  apply ha.cong
  intro x
  cases e : a x
  · have hn : ¬P x := fun h => by have := (t x).mpr h; simp_all
    exact (decide_eq_false hn).symm
  · exact (decide_eq_true ((t x).mp e)).symm

theorem of_decide [d : DecidablePred P]
    (h : BitCan A (fun x => @Decidable.decide (P x) (d x))) : Test A P := by
  exact ⟨_,h,fun _ => decide_eq_true_iff⟩

theorem not (h : Test A P) : Test A (fun x => ¬P x) := by
  obtain ⟨a,ha,t⟩ := h
  exact ha.not.test.cong fun x => by simp [← t]

theorem or (h : Test A P) (k : Test A Q) : Test A (fun x => P x ∨ Q x) := by
  obtain ⟨a,ha,t⟩ := h
  obtain ⟨b,hb,s⟩ := k
  exact (ha.or hb).test.cong fun x => by simp [t,s]

theorem and (h : Test A P) (k : Test A Q) : Test A (fun x => P x ∧ Q x) := by
  obtain ⟨a,ha,t⟩ := h
  obtain ⟨b,hb,s⟩ := k
  exact (ha.and hb).test.cong fun x => by simp [t,s]

theorem le (hf : NatCan A f) (hg : NatCan A g) : Test A (fun x => f x ≤ g x) :=
  (hf.le hg).test.cong fun x => by simp

theorem lt (hf : NatCan A f) (hg : NatCan A g) : Test A (fun x => f x < g x) :=
  (hf.lt hg).test.cong fun x => by simp

theorem eq (hf : NatCan A f) (hg : NatCan A g) : Test A (fun x => f x = g x) :=
  (hf.eq hg).test.cong fun x => by simp

theorem condNat (h : Test A P) [DecidablePred P] (hf : NatCan A f) (hg : NatCan A g) :
    NatCan A (fun x => if P x then f x else g x) :=
  (h.decide.condNat hf hg).cong fun x => by simp

theorem split (h : Test A P) {v : X → V}
    (hp : Can (A.via (Subtype.val : {x // P x} → X)) (fun x => v x.val))
    (hq : Can (A.via (Subtype.val : {x // ¬P x} → X)) (fun x => v x.val)) :
    Can A v := by
  obtain ⟨a,ha,t⟩ := h
  apply Can.casesZero ha.toNat
  · let j (x : {x // (a x).toNat = 0}) : {x // ¬P x} := ⟨x.val,by
      rw [← t]; have := x.property; intro ht; simp [ht] at this⟩
    exact hq.pull (u:=j) ⟨.input _,(A.via _).arg⟩
  · let j (x : {x // (a x).toNat ≠ 0}) : {x // P x} := ⟨x.val,by
      rw [← t]; have := x.property; cases e : a x.val <;> simp_all⟩
    exact hp.pull (u:=j) ⟨.input _,(A.via _).arg⟩

end Test

/-- A bounded search suffices if the stop test can be implemented correctly
    through the first success. No simulation of later candidates is needed. -/
theorem NatCan.search (hn : NatCan A n) (hit : ∀ x, f x ≤ n x)
    (check : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : Y → Nat}, Access A B u → NatCan B j →
      (∀ y, j y ≤ f (u y)) → Test B (fun y => f (u y) ≤ j y)) :
    NatCan A f := by
  have st : NatCan A (fun x => Nat.min (n x) (f x)) := by
    apply hn.iterate (fun x i => Nat.min i (f x)) _ hn.size
    · intro x i hi; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt hi)
    · intro Y B u i h _ hi _
      obtain ⟨b,hb,e⟩ := check h hi (fun _ => Nat.min_le_right _ _)
      apply (hb.condNat hi hi.inc).cong
      intro y
      simp only [e,Nat.min_def]
      repeat' first | omega | split
    · apply (A.lit 0).cong
      intro x; simp
  exact st.cong fun x => Nat.min_eq_right (hit x)

theorem NatCan.eval (h : NatCan A n) (p : Budget) :
    NatCan A (fun x => p.eval (n x)) := by
  induction p with
  | var => exact h
  | con k => exact A.lit k
  | plus p q a b => exact a.add b
  | times p q a b => exact a.mul b

theorem NatCan.searchSmall (hn : NatCan A n) (bound : Small n f)
    (check : ∀ {Y : Type} {B : View Y} {u : Y → X} {j : Y → Nat}, Access A B u → NatCan B j →
      (∀ y, j y ≤ f (u y)) → Test B (fun y => f (u y) ≤ j y)) :
    NatCan A f := by
  obtain ⟨p,hp⟩ := bound
  exact (hn.eval p).search hp check

theorem NatCan.div (hf : NatCan A f) (hg : NatCan A g) : NatCan A (fun x => f x / g x) := by
  apply hf.search (fun x => Nat.div_le_self _ _)
  intro Y B u j h hj _
  have hn := hg.pull h
  apply ((Test.eq hn (B.lit 0)).or (Test.lt (hf.pull h) (hj.inc.mul hn))).cong
  intro y
  by_cases hz : g (u y) = 0
  · simp [hz]
  · have ht := @Nat.le_div_iff_mul_le (g (u y)) (j y + 1) (f (u y)) (by omega)
    omega

theorem NatCan.mod (hf : NatCan A f) (hg : NatCan A g) : NatCan A (fun x => f x % g x) := by
  apply (hf.sub (hg.mul (hf.div hg))).cong
  intro x
  have := Nat.mod_add_div (f x) (g x)
  omega

theorem Test.dvd (hf : NatCan A f) (hg : NatCan A g) : Test A (fun x => f x ∣ g x) :=
  (Test.eq (hg.mod hf) (A.lit 0)).cong fun _ => Nat.dvd_iff_mod_eq_zero.symm

end HardRank
#print axioms HardRank.NatCan.searchSmall
#print axioms HardRank.NatCan.div
