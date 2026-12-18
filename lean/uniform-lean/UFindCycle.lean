import UCompanion
import UDigits

noncomputable section
namespace HardRank.Orbit
variable {X : Type} {A : View X} {F : Type} [Field F]
    {e : Numbering F} {d n j : X → ℕ} {c v : (x : X) → Vec F (d x)}

theorem can_unit (e : Numbering F) (hd : NatCan A d) (hj : NatCan A j) :
    Vector A (fun _ => e) (fun x => unit F (d x) (j x)) := by
  apply Vector.tab hd
  intro Y B u i a hi
  exact (Test.eq (hj.pull a) hi).iteElem (Elem.const B e 1) (Elem.const B e 0)

theorem can_advance (hd : NatCan A d) (hc : Vector A (fun _ => e) c)
    (hv : Vector A (fun _ => e) v) :
    Vector A (fun _ => e) (fun x => advance (c x) (v x)) := by
  apply Vector.tab hd
  intro Y B u k a hk
  simp only [advance,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (FieldOps.fixed B e).sum (hd.pull a)
  intro Z C t i b hi
  have h := a.trans b
  apply (FieldOps.fixed C e).mul ((hv.pull h).get i hi)
  have hh := (Test.lt hi.inc (hd.pull h)).iteElem
    ((can_unit e (hd.pull h) hi.inc).get (fun z => k (t z)) (hk.pull b))
    ((hc.pull h).get (fun z => k (t z)) (hk.pull b))
  apply hh.cong
  intro z
  dsimp only [move]
  split <;> rfl

theorem can_orbit (hd : NatCan A d) (hc : Vector A (fun _ => e) c) (hj : NatCan A j) :
    Vector A (fun _ => e) (fun x => orbit (c x) (j x)) := by
  have bound := ((A.lit 2).add (hd.mul (A.lit (1+(e.card+2))))).size
  apply Can.iterate hj (fun x i => e.vec (orbit (c x) i)) (can_unit e hd (A.lit 0)).can bound
  · exact fun x _ _ => e.vec_bound _
  intro Y B u i a _ hs _
  exact can_advance (hd.pull a) (hc.pull a)
    (v:=fun y => orbit (c (u y)) (i y)) hs

theorem can_table (hd : NatCan A d) (hc : Vector A (fun _ => e) c)
    (hq : NatCan A (fun x => Nat.card F ^ d x))
    (i : (x : X) → Fin (Nat.card F ^ d x)) (hi : NatCan A (fun x => (i x).val)) :
    Vector A (fun _ => e) (fun x => table (c x) (i x)) := by
  have hz : Vector A (fun _ => e) (fun x => (0 : Vec F (d x))) := by
    apply Vector.tab hd
    intro Y B u j a hj
    exact Elem.const B e 0
  apply Can.cong ((hi.lt hq.dec).cond (can_orbit hd hc hi).can hz.can)
  intro x
  simp only [table,decide_eq_true_eq]
  split <;> rfl

theorem can_full (hd : NatCan A d) (hc : Vector A (fun _ => e) c)
    (hq : NatCan A (fun x => Nat.card F ^ d x)) :
    Test A (fun x => Full (c x)) := by
  apply Test.and _ (Vector.eq hd (can_orbit hd hc hq.dec) (can_unit e hd (A.lit 0)))
  change Test A (fun x => ∀ i j, table (c x) i = table (c x) j → i = j)
  apply Test.allFin hq
  intro Y B u i a hi
  apply Test.allFin (hq.pull a)
  intro Z C t k b hk
  have h := a.trans b
  have hf := can_table (hd.pull a) (hc.pull a) (hq.pull a) i hi
  have hg := can_table (hd.pull h) (hc.pull h) (hq.pull h) k hk
  apply (((Vector.eq (hd.pull h) (hf.pull b) hg).not).or (Test.eq (hi.pull b) hk)).cong
  intro z
  simp only [imp_iff_not_or,Fin.ext_iff]

/-- The program enumerates q^D candidates. This is polynomial here because
    D is the small degree used in the folded determinant construction. -/
theorem find_full (F : Type) [Field F] [Finite F] (hn : NatCan A n) (hp : ∀ x, 0 < n x) :
    let d := fun x => Nat.clog (Nat.card F) (n x * n x + 1)
    NatCan A d ∧ ∃ c : (x : X) → Vec F (d x), Vector A (fun _ => numbering F) c ∧
      ∀ x, Full (c x) := by
  intro d
  let e := numbering F
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hd : NatCan A d := hn.logDegree hq hp
  have hb : Small A.size (fun x => Nat.card F ^ d x) :=
    (((hn.mul hn).inc).mul (A.lit (Nat.card F))).size.le fun x =>
      (DistanceRank.field_size_bound hq (hp x) rfl).le
  have hpow := (A.lit (Nat.card F)).powOfBound hd hb
  have ex : ∀ x, ∃ i < Nat.card F ^ d x, Full (e.digits (d x) i) := by
    intro x
    obtain ⟨c,hc⟩ := exists_full F (D:=d x) (Nat.clog_pos hq (by have := hp x; nlinarith))
    obtain ⟨i,h,hi⟩ := e.covers c
    exact ⟨i,h,hi.symm ▸ hc⟩
  have tst : ∀ {Y : Type} {B : View Y} {u : Y → X} {i : Y → ℕ}, Access A B u → NatCan B i →
      (∀ y, i y < Nat.card F ^ d (u y)) → Test B (fun y => Full (e.digits (d (u y)) (i y))) := by
    intro Y B u i a hi _
    have hu := hd.pull a
    have hv := can_digits (e:=fun _ => e) (B.lit e.card) hu (a.size.trans (hb.lift u)) hi
    exact can_full hu hv (hpow.pull a)
  obtain ⟨i,hi,he⟩ := select hpow _ ex tst
  exact ⟨hd,_,can_digits (e:=fun _ => e) (A.lit e.card) hd hb hi,fun x => (he x).2⟩

end HardRank.Orbit
#print axioms HardRank.Orbit.can_orbit
#print axioms HardRank.Orbit.find_full
