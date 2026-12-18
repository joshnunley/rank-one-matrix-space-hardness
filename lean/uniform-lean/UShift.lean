import USiteRead
namespace HardRank
open Polynomial Outer
noncomputable section

theorem shifted {K : Type} [Field K] (a : K) (f : Polynomial K) (j : ℕ) :
    (f * (X - C a)).coeff j =
      (if j = 0 then 0 else f.coeff (j-1)) - f.coeff j * a := by
  rw [mul_sub,coeff_sub,coeff_mul_C]
  cases j with
  | zero => simp
  | succ j => simp [coeff_mul_X]

variable {X : Type} {A : View X} {K : X → Type} [∀ x, Field (K x)]
    {r : (x : X) → Numbering (K x)} {n d m : X → ℕ}
    {f : (x : X) → Polynomial (K x)} {a : (x : X) → K x}

/-- Multiply by powers of a linear factor, retaining just the requested
    prefix of coefficients, even when the actual degree exceeds the prefix. -/
theorem FieldOps.shift (k : FieldOps A r) (hn : NatCan A n) (hd : NatCan A d)
    (ha : Elem A r a) (hf : Vector A r (fun x => coefs (n x) (f x))) :
    Vector A r (fun x => coefs (n x) (f x * (Polynomial.X - C (a x)) ^ d x)) := by
  let p (x : X) (i : ℕ) := f x * (Polynomial.X - C (a x)) ^ i
  let st (x : X) (i : ℕ) := coefs (n x) (p x i)
  have h0 : Vector A r (fun x => st x 0) := hf.cong fun x => by simp [st,p]
  apply Vector.iterate hn hd k.size st h0
  intro Y B u i b _ hv _
  apply Vector.tab (hn.pull b)
  intro Z D v j g hj
  let t := b.trans g
  have kg := k.pull t
  let l (z : Z) : Fin (n (u (v z))) := ⟨(j z).val-1,(Nat.sub_le _ _).trans_lt (j z).isLt⟩
  have hprev := (Test.eq hj (D.lit 0)).iteElem kg.zero
    ((hv.pull g).get l (hj.sub (D.lit 1)))
  have hcur := (hv.pull g).get j hj
  apply (kg.sub hprev (kg.mul hcur (ha.pull t))).cong
  intro z
  dsimp only [st,p,coefs,l]
  rw [pow_succ,← mul_assoc,shifted]

theorem FieldOps.extend (k : FieldOps A r) (hm : NatCan A m)
    (hn : NatCan A n) (he : ∀ x, 0 < n x) {v : (x : X) → Arr (K x) (n x)} (hv : Vector A r v) :
    Vector A r (fun x => coefs (m x) (unroll (K x) (n x) (v x))) := by
  have hc : Vector A r (fun x => coefs (n x) (unroll (K x) (n x) (v x))) :=
    hv.cong fun x => funext fun i => (unroll_coeff _ _).symm
  apply Vector.tab hm
  intro Y B u j g hj
  exact Vector.coefficient (k.pull g) (hn.pull g)
    (f:=fun y => unroll (K (u y)) (n (u y)) (v (u y))) (hc.pull g)
    (fun y => unroll_nat (he _) _) hj

theorem FieldOps.series (k : FieldOps A r) (hn : NatCan A n) (ha : Elem A r a)
    {v : (x : X) → Arr (K x) (n x)} (hv : Vector A r v) :
    Elem A r (fun x => Outer.series (v x) (a x)) := by
  apply k.sum hn
  intro Y B u i b hi
  exact (k.pull b).mul ((hv.pull b).get i hi) ((k.pull b).pow hi (ha.pull b))

end
end HardRank
#print axioms HardRank.FieldOps.shift
#print axioms HardRank.FieldOps.extend
