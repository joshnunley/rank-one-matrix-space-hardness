import UTime

namespace HardRank

/-- A loop invariant on the actually reachable states is sufficient. -/
theorem Prog.steps_cost {x : V} {p : Prog} {n C : Nat} {st : Nat → V}
    (h : ∀ i, i < n → (p.run (frame x i (st i))).1 = st (i+1) ∧
      (frame x i (st i)).weight + (p.run (frame x i (st i))).2 + 1 ≤ C) :
    (steps p.run x (st 0) n).1 = st n ∧
    (steps p.run x (st 0) n).2 ≤ (st 0).weight + 1 + n*C := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    obtain ⟨e,t⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨a,b⟩ := h n (Nat.lt_succ_self _)
    simp only [steps,e,a,Nat.succ_mul, true_and]
    omega

variable {X : Type} {A : View X} {n : X → Nat}
namespace Can

theorem iterate (hn : NatCan A n) (st : X → Nat → V)
    (h0 : Can A fun x => st x 0) {cap : X → Nat} (hb : Small A.size cap)
    (inv : ∀ x i, i < n x → (st x i).weight ≤ cap x)
    (step : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : Y → Nat},
      Access A B u → NatCan B i → Can B (fun y => st (u y) (i y)) →
      (∀ y, i y < n (u y)) → Can B (fun y => st (u y) (i y + 1))) :
    Can A (fun x => st x (n x)) := by
  let Y := {q : X × Nat // q.2 < n q.1}
  let u : Y → X := fun y => y.val.1
  let i : Y → Nat := fun y => y.val.2
  have hlt : ∀ y, i y < n (u y) := fun y => y.property
  have hcap : Small A.size (fun x => 1 + (1 + (A.data x).weight + (n x + 2)) + cap x) :=
    ((Small.const _ 1).add (((Small.const _ 1).add A.small).add
      (hn.size.add (Small.const _ 2)))).add hb
  let B : View Y := ⟨fun y => A.size (u y),
    fun y => Prog.frame (A.data (u y)) (i y) (st (u y) (i y)), by
      apply (hcap.lift u).le
      intro y
      have hs := inv (u y) (i y) (hlt y)
      have := hlt y
      simp only [Prog.frame,V.weight_pair,V.weight_num]
      omega⟩
  have ha : Access A B u := ⟨.input _, B.arg.left.left⟩
  have hi : NatCan B i := B.arg.left.right
  obtain ⟨p,hp,ht⟩ := step ha hi B.arg.right hlt
  obtain ⟨C,hC⟩ := ((B.small.add ht).add (Small.const _ 1))
  have hrun (x : X) := Prog.steps_cost (p:=p) (st:=st x) (x:=A.data x)
    (n:=n x) (C:=C.eval (A.size x))
    (fun j hj => ⟨hp ⟨(x,j),hj⟩,hC ⟨(x,j),hj⟩⟩)
  have cost := ((h0.size.add (Small.const _ 1)).add (hn.size.mul (Small.eval _ C)))
  have count := Can.size hn
  obtain ⟨pc,hc,tc⟩ := hn
  obtain ⟨pz,hz,tz⟩ := h0
  refine ⟨.loop pc pz p,fun x => ?_,?_⟩
  · simp only [Prog.run,hc,hz,V.value_num]
    exact (hrun x).1
  · simp only [Prog.run,hc,hz,V.value_num]
    exact (((tc.add count).add tz).add (cost.le (fun x => (hrun x).2))).add (Small.const _ 1)

/-- Lazy branching. The two proofs only need to work on their own domains. -/
theorem casesZero (hn : NatCan A n) {f : X → V}
    (hz : Can (A.via (Subtype.val : {x // n x = 0} → X)) (fun x => f x.val))
    (hs : Can (A.via (Subtype.val : {x // n x ≠ 0} → X)) (fun x => f x.val)) :
    Can A f := by
  have wt := Can.size hn
  obtain ⟨c,hc,tc⟩ := hn
  obtain ⟨p,hp,a,ha⟩ := hz
  obtain ⟨q,hq,b,hb⟩ := hs
  refine ⟨.branch c p q,fun x => ?_,?_⟩
  · simp only [Prog.run,hc,V.value_num]
    split
    · exact hp ⟨x,by assumption⟩
    · exact hq ⟨x,by assumption⟩
  · apply (((tc.add wt).add ((Small.eval _ a).add (Small.eval _ b))).add (Small.const _ 1)).le
    intro x
    simp only [Prog.run,hc,V.value_num]
    split
    · rename_i h
      have ha' : (p.run (A.data x)).2 ≤ a.eval (A.size x) := ha ⟨x,h⟩
      omega
    · rename_i h
      have hb' : (q.run (A.data x)).2 ≤ b.eval (A.size x) := hb ⟨x,h⟩
      omega

theorem ifZero (hn : NatCan A n) {f g : X → V} (hf : Can A f) (hg : Can A g) :
    Can A (fun x => if n x = 0 then f x else g x) := by
  apply casesZero hn
  · exact (hf.pull (A.access _)).cong fun x => (if_pos x.property).symm
  · exact (hg.pull (A.access _)).cong fun x => (if_neg x.property).symm

end Can

theorem View.constant (A : View X) (v : V) : Can A (fun _ => v) := by
  induction v with
  | num n => exact A.lit n
  | pair a b ha hb => exact ha.pair hb

theorem NatCan.iterate (hn : NatCan A n) (st : X → Nat → Nat)
    (h0 : NatCan A fun x => st x 0) {cap : X → Nat} (hb : Small A.size cap)
    (inv : ∀ x i, i < n x → st x i ≤ cap x)
    (step : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : Y → Nat},
      Access A B u → NatCan B i → NatCan B (fun y => st (u y) (i y)) →
      (∀ y, i y < n (u y)) → NatCan B (fun y => st (u y) (i y + 1))) :
    NatCan A (fun x => st x (n x)) :=
  Can.iterate hn (fun x j => V.num (st x j)) h0 (hb.add (Small.const _ 2))
    (fun x j hj => Nat.add_le_add_right (inv x j hj) _) step

end HardRank
#print axioms HardRank.Can.iterate
#print axioms HardRank.Can.casesZero
