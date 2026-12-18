import URun
noncomputable section
namespace HardRank

/-- Variable prime fields use their canonical representatives. -/
def residue (p : ℕ) [NeZero p] : Numbering (ZMod p) :=
  ⟨p,⟨fun a => ⟨a.val,a.val_lt⟩,fun i => (i.val : ZMod p),fun a => ZMod.natCast_zmod_val a,
    fun i => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])⟩⟩

variable {X : Type} {A : View X} {p : X → ℕ}

theorem Elem.identify {K : X → Type} {r : (x : X) → Numbering (K x)}
    (hr : NatCan A (fun x => (r x).card)) (v : (x : X) → K x)
    (ht : ∀ {Y : Type} {B : View Y} {u : Y → X} {w : (y : Y) → K (u y)},
     Access A B u → Elem B (fun y => r (u y)) w → Test B (fun y => v (u y) = w y)) :
    Elem A r v := by
  apply hr.search (fun x => ((r x).ix (v x)).isLt.le)
  intro Y B u j a hj hle
  let i (y : Y) : Fin (r (u y)).card := ⟨j y,(hle y).trans_lt ((r (u y)).ix (v (u y))).isLt⟩
  apply (ht a (Elem.unindex (fun y => r (u y)) i hj)).cong
  intro y
  rw [Equiv.eq_symm_apply,Fin.ext_iff]
  exact ⟨fun h => h.le,fun h => le_antisymm h (hle y)⟩

variable [∀ x, Fact (p x).Prime]

theorem prime_add (hp : NatCan A p) {v w : (x : X) → ZMod (p x)}
    (hv : Elem A (fun x => residue (p x)) v) (hw : Elem A (fun x => residue (p x)) w) :
    Elem A (fun x => residue (p x)) (fun x => v x + w x) :=
  ((hv.idx.add hw.idx).mod hp).cong fun x => (ZMod.val_add (v x) (w x)).symm

theorem prime_mul (hp : NatCan A p) {v w : (x : X) → ZMod (p x)}
    (hv : Elem A (fun x => residue (p x)) v) (hw : Elem A (fun x => residue (p x)) w) :
    Elem A (fun x => residue (p x)) (fun x => v x * w x) :=
  ((hv.idx.mul hw.idx).mod hp).cong fun x => (ZMod.val_mul (v x) (w x)).symm

theorem prime_ops (hp : NatCan A p) : FieldOps A (fun x => residue (p x)) := by
  have hz : Elem A (fun x => residue (p x)) (fun _ => 0) :=
    (A.lit 0).cong fun x => (ZMod.val_zero (n:=p x)).symm
  have ho : Elem A (fun x => residue (p x)) (fun _ => 1) :=
    (A.lit 1).cong fun x => (ZMod.val_one (p x)).symm
  refine ⟨hp,hz,ho,?_,?_,?_,?_⟩
  · intro Y B u v w a; exact prime_add (hp.pull a)
  · intro Y B u v w a; exact prime_mul (hp.pull a)
  · intro Y B u v a hv
    apply Elem.identify (hp.pull a)
    intro Z C t w b hw
    have g := a.trans b
    apply ((prime_add (hp.pull g) (hv.pull b) hw).eq (hz.pull g)).cong
    intro z; exact add_eq_zero_iff_neg_eq
  · intro Y B u v a hv
    apply Elem.identify (hp.pull a)
    intro Z C t w b hw
    have g := a.trans b
    have k := hv.pull b
    have h0 := k.eq (hz.pull g)
    have h1 := (prime_mul (hp.pull g) k hw).eq (ho.pull g)
    apply ((h0.and (hw.eq (hz.pull g))).or h1).cong
    intro z
    by_cases h : v (t z) = 0
    · simp [h,eq_comm]
    · simp only [h,false_and,false_or]
      exact ⟨fun hm => inv_eq_of_mul_eq_one_right hm,fun he => by rw [← he,mul_inv_cancel₀ h]⟩

theorem prime_cast (hp : NatCan A p) {f : X → ℕ} (hf : NatCan A f) :
    Elem A (fun x => residue (p x)) (fun x => (f x : ZMod (p x))) :=
  (hf.mod hp).cong fun x => (ZMod.val_natCast (p x) (f x)).symm

end HardRank
#print axioms HardRank.prime_ops
