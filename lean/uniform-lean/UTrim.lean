import UCanSolve
import TrimMap

namespace HardRank
open Polynomial Shortening
noncomputable section

theorem ordinary_lower {K : Type} [Field K] (d : ℕ) (a : K) (f : K[X]) (i : ℕ) :
    (Jet.lower d a f).coeff i = ((i:K) - d) * f.coeff i -
      a * ((i+1:ℕ):K) * f.coeff (i+1) := by
  rw [Jet.lower,sub_mul,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_derivative]
  cases i with
  | zero => rw [coeff_X_mul_zero]; push_cast; ring
  | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

def lowered {K : Type} [Field K] (n : ℕ) (a : K) (f : K[X]) : ℕ → K[X]
  | 0 => f
  | i+1 => Jet.lower (n-(i+1)) a (lowered n a f i)

theorem lowered_shift {K : Type} [Field K] (n : ℕ) (a : K) (f : K[X]) (i : ℕ) :
    lowered (n+1) a f (i+1) = lowered n a (Jet.lower n a f) i := by
  induction i with
  | zero => simp [lowered]
  | succ i ih => rw [lowered,ih,lowered,Nat.succ_sub_succ_eq_sub]

theorem lowered_eq {K : Type} [Field K] (d t : ℕ) (a : K) (f : K[X]) :
    lowered (d+t) a f t = Jet.trim d t a f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ,lowered_shift,ih,Jet.trim]

theorem lowered_degree {K : Type} [Field K] {n : ℕ} (a : K) {f : K[X]}
    (hf : f.natDegree < n) {i : ℕ} (hi : i < n) : (lowered n a f i).natDegree < n := by
  have h := Jet.trim_deg (t:=i) (show 0 < n-i by omega) a
    (hf.trans_eq (Nat.sub_add_cancel hi.le).symm)
  rw [← lowered_eq,Nat.sub_add_cancel hi.le] at h
  exact h.trans_le (Nat.sub_le _ _)

variable {X : Type} {A : View X} {K : X → Type} [∀ x, Field (K x)]
    {r : (x : X) → Numbering (K x)} {d t n j : X → ℕ}
    {a : (x : X) → K x} {f : (x : X) → Polynomial (K x)}

theorem FieldOps.cast (k : FieldOps A r) (hn : NatCan A n) :
    Elem A r (fun x => (n x : K x)) := by
  apply k.iterate hn (fun x i => (i : K x)) (k.zero.cong fun _ => Nat.cast_zero.symm)
  intro Y B u i b _ hi _
  exact ((k.pull b).add hi (k.one.pull b)).cong fun _ => (Nat.cast_succ _).symm

def coefs {K : Type} [Field K] (n : ℕ) (f : Polynomial K) : Fin n → K := fun i => f.coeff i.val

theorem Vector.coefficient (k : FieldOps A r) (hn : NatCan A n)
    (hv : Vector A r (fun x => coefs (n x) (f x))) (hdeg : ∀ x, (f x).natDegree < n x)
    (hj : NatCan A j) : Elem A r (fun x => (f x).coeff (j x)) := by
  apply (Test.lt hj hn).casesElem
  · let Y := {x // j x < n x}
    let b := A.access (Subtype.val : Y → X)
    exact (hv.pull b).get (fun y => ⟨j y.val,y.property⟩) (hj.pull b)
  · let Y := {x // ¬j x < n x}
    let b := A.access (Subtype.val : Y → X)
    apply (k.zero.pull b).cong
    intro y; exact (coeff_eq_zero_of_natDegree_lt ((hdeg y.val).trans_le
      (le_of_not_gt y.property))).symm

theorem can_trim (k : FieldOps A r) (hd : NatCan A d) (ht : NatCan A t) (ha : Elem A r a)
    (hf : Vector A r (fun x => coefs (d x+t x) (f x)))
    (hdeg : ∀ x, (f x).natDegree < d x+t x) :
    Vector A r (fun x => coefs (d x) (Jet.trim (d x) (t x) (a x) (f x))) := by
  let n (x : X) := d x+t x
  let st (x : X) (i : ℕ) := coefs (n x) (lowered (n x) (a x) (f x) i)
  have hn := hd.add ht
  have h : Vector A r (fun x => st x (t x)) := by
    apply Vector.iterate hn ht k.size st hf
    intro Y B u i b hi hv hlt
    have hbound (y : Y) : (lowered (n (u y)) (a (u y)) (f (u y)) (i y)).natDegree < n (u y) :=
      lowered_degree _ (hdeg _) ((hlt y).trans_le (Nat.le_add_left _ _))
    apply Vector.tab (hn.pull b)
    intro Z C v j g hj
    have z := b.trans g
    have kg := k.pull z
    have h1 := kg.cast hj
    have h2 := kg.cast ((hn.pull z).sub (hi.inc.pull g))
    have h3 := (hv.pull g).get j hj
    have h4 := Vector.coefficient kg (hn.pull z)
      (f:=fun x => lowered (n (u (v x))) (a (u (v x))) (f (u (v x))) (i (v x)))
      (hv.pull g) (fun x => hbound (v x)) hj.inc
    apply (kg.sub (kg.mul (kg.sub h1 h2) h3)
      (kg.mul (kg.mul (ha.pull z) (kg.cast hj.inc)) h4)).cong
    intro x; exact (ordinary_lower _ _ _ _).symm
  apply Vector.tab hd
  intro Y B u i b hi
  let j (y : Y) : Fin (n (u y)) := ⟨(i y).val,(i y).isLt.trans_le (Nat.le_add_right _ _)⟩
  apply ((h.pull b).get j hi).cong
  intro y; simp only [st,n,lowered_eq,coefs]; rfl

end
end HardRank
#print axioms HardRank.can_trim
