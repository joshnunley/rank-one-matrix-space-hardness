import UFindCycle
import UMatrix

/- The complete uniform transfer, from a supplied parity check matrix to a
   parity check matrix for the rank problem. No field oracle. -/
noncomputable section
namespace HardRank
open DistanceRank Matrix Module

variable {F : Type} [Field F] {n t r b D : ℕ}

def unpack (F : Type) [Field F] (n : ℕ) : (Fin (n*n) → F) ≃ₗ[F] Square F n where
  toFun v := Matrix.of fun i j => v (finProdFinEquiv (i,j))
  invFun M := flat M ∘ finProdFinEquiv.symm
  left_inv v := by
    funext k
    change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
    rw [Equiv.apply_symm_apply]
  right_inv M := by
    ext i j
    change flat M (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = M i j
    rw [finProdFinEquiv.symm_apply_apply]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def spaceOf (R : Matrix (Fin r) (Fin (n*n)) F) : Submodule F (Square F n) :=
  (LinearMap.ker R.mulVecLin).map (unpack F n).toLinearMap

theorem mem_spaceOf (R : Matrix (Fin r) (Fin (n*n)) F) (M : Square F n) :
    M ∈ spaceOf R ↔ R *ᵥ (unpack F n).symm M = 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    simp only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact hv
  · intro h
    exact ⟨_,h,(unpack F n).apply_symm_apply _⟩

namespace Orbit

def rows (n r b D : ℕ) := n*r + n*(b*D)

def rowEquiv (n r b D : ℕ) : Fin (rows n r b D) ≃ Tests n r b D :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)))

def array (H : Matrix (Fin r) (Fin n) F) (c : Vec F D) (b : ℕ) :
    Matrix (Fin (rows n r b D)) (Fin (n*n)) F :=
  (checks H c b).submatrix (rowEquiv n r b D) finProdFinEquiv.symm

theorem mem_array (H : Matrix (Fin r) (Fin n) F) (c : Vec F D) (b : ℕ) (M : Square F n) :
    M ∈ spaceOf (array H c b) ↔ checks H c b *ᵥ flat M = 0 := by
  rw [mem_spaceOf,array,submatrix_mulVec_equiv]
  have eq : ((unpack F n).symm M) ∘ finProdFinEquiv = flat M := by
    funext i
    exact congrArg (flat M) (finProdFinEquiv.symm_apply_apply _)
  rw [Equiv.symm_symm,eq]
  constructor
  · intro h
    funext i
    obtain ⟨j,rfl⟩ := (rowEquiv n r b D).surjective i
    exact congrFun h j
  · intro h; rw [h]; rfl

theorem Full.array_transfer [Finite F] (hn : 0 < n) (ht : 0 < t)
    (H : Matrix (Fin r) (Fin n) F) {c : Vec F D} (hc : Full c)
    (hd : D = Nat.clog (Nat.card F) (n*n+1)) :
    Transfers (LinearMap.ker H.mulVecLin) t D (spaceOf (array H c ((n-1)/(D*t)))) := by
  obtain ⟨L,hl,h⟩ := hc.transfer hn ht H hd
  have e : spaceOf (array H c ((n-1)/(D*t))) = L :=
    Submodule.ext fun M => (mem_array _ _ _ M).trans (hl M)
  rw [e]
  exact h

variable {X : Type} {A : View X} {r n d b t : X → ℕ}
    {H : (x : X) → Matrix (Fin (r x)) (Fin (n x)) F} {c : (x : X) → Vec F (d x)}
    {e : Numbering F}

theorem can_array (hn : NatCan A n) (hr : NatCan A r) (hd : NatCan A d) (hb : NatCan A b)
    (hh : Mat A (fun _ => e) H) (hc : Vector A (fun _ => e) c) :
    Mat A (fun _ => e) (fun x => array (H x) (c x) (b x)) := by
  apply Mat.tab ((hn.mul hr).add (hn.mul (hb.mul hd))) (hn.mul hn)
  intro Y B u i j a hi hj
  let col (y : Y) := finProdFinEquiv.symm (j y)
  obtain ⟨h1,h2⟩ := (hn.pull a).unpair j hj
  let read (y : Y) (z : Fin (n (u y) * r (u y)) ⊕ Fin (n (u y)*(b (u y)*d (u y)))) :=
    checks (H (u y)) (c (u y)) (b (u y))
      ((Equiv.sumCongr finProdFinEquiv.symm (finProdFinEquiv.symm.trans
        (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm))) z) (col y)
  apply Elem.sumCases ((hn.mul hr).pull a) i hi read
  · intro Z C v k g hk
    have p := a.trans g
    obtain ⟨h3,h4⟩ := (hr.pull p).unpair k hk
    have heq : Test C (fun z => (finProdFinEquiv.symm (k z)).1 = (col (v z)).1) :=
      (Test.eq h3 (h1.pull g)).cong fun _ => Fin.ext_iff.symm
    exact heq.iteElem
      ((hh.pull p).get (fun z => (finProdFinEquiv.symm (k z)).2) (fun z => (col (v z)).2)
        h4 (h2.pull g)) (Elem.const C e 0)
  · intro Z C v k g hk
    have p := a.trans g
    obtain ⟨h3,h4⟩ := ((hb.mul hd).pull p).unpair k hk
    obtain ⟨h5,h6⟩ := (hd.pull p).unpair (fun z => (finProdFinEquiv.symm (k z)).2) h4
    have hpow := (((hb.pull p).mul h3).add h5).mul (h1.pull g)
    have hval := can_orbit (hd.pull p) (hc.pull p) hpow
    have heq : Test C (fun z => (finProdFinEquiv.symm (k z)).1 = (col (v z)).2) :=
      (Test.eq h3 (h2.pull g)).cong fun _ => Fin.ext_iff.symm
    exact heq.iteElem (hval.get
      (fun z => (finProdFinEquiv.symm (finProdFinEquiv.symm (k z)).2).2) h6) (Elem.const C e 0)

/-- A single program for the parity-check transfer in arbitrary input families.
    The source need only print the input matrix and its dimensions and threshold. -/
theorem uniform_transfer [Finite F] (hn : NatCan A n) (hr : NatCan A r) (ht : NatCan A t)
    (hp : ∀ x, 0 < n x) (htp : ∀ x, 0 < t x) (hh : Mat A (fun _ => numbering F) H) :
    ∃ (k : X → ℕ) (R : (x : X) → Matrix (Fin (k x)) (Fin (n x * n x)) F),
      NatCan A k ∧ Mat A (fun _ => numbering F) R ∧
      ∀ x, Transfers (LinearMap.ker (H x).mulVecLin) (t x)
        (Nat.clog (Nat.card F) (n x * n x + 1)) (spaceOf (R x)) := by
  obtain ⟨hd,c,hc,hfull⟩ := find_full F hn hp
  have hb := hn.dec.div (hd.mul ht)
  exact ⟨_,_,(hn.mul hr).add (hn.mul (hb.mul hd)),can_array hn hr hd hb hh hc,
    fun x => (hfull x).array_transfer (hp x) (htp x) (H x) rfl⟩

end Orbit
end HardRank
#print axioms HardRank.Orbit.uniform_transfer
