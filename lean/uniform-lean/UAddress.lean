import UFilter
namespace HardRank.Start
open Outer AxisFit Shortening Transport TableCode
open scoped Classical
noncomputable section

variable {T : Type} [Field T] {b h n : ℕ}

def cubeCoord (x : Cube T n) : Fin n → T := fun j => coord n j x

def cubeEquiv (T : Type) [Field T] (n : ℕ) : Cube T n ≃ (Fin n → T) where
  toFun := cubeCoord
  invFun := Outer.cube n
  left_inv := fun x => cube_ext fun i hi => coord_cube (cubeCoord x) ⟨i,hi⟩
  right_inv := fun f => funext (coord_cube f)

def axes (n : ℕ) := (Numbering.fin n).prod (Numbering.fin n)
def cubes (r : Numbering T) (n : ℕ) := (r.powers n).via (cubeEquiv T n)
def raw (r : Numbering T) (n : ℕ) := (axes n).opt.prod (cubes r n)
def sites (r : Numbering T) (n : ℕ) : Numbering (Site T n) :=
  (raw r n).keep (Set.range canonical)
def edges (r : Numbering T) (n : ℕ) : Numbering (EdgeId T n) := (axes n).prod (cubes r n)

def equations : Numbering Eqn := ⟨11,Fintype.equivOfCardEq (by decide)⟩

/-- The abstract permutation ids does not occur in the computed indices.
    Both copies and auxiliary rows have specified numbers. -/
def rowIds (b : ℕ) : Numbering (RowId b) :=
  ((Numbering.fin 3).sum (equations.prod (Numbering.fin (3*b)))).via (ids (3*b)).symm

def powers (b : ℕ) := Numbering.fin (degree b+1)
def cells (b h : ℕ) : Numbering (Cell b h) :=
  (rowIds b).prod ((powers b).prod ((powers b).prod (Numbering.fin (digitsWidth b h))))
def components (b h : ℕ) : Numbering (Component b h) :=
  (rowIds b).prod ((powers b).prod (Numbering.fin (digitsWidth b h + (degree b+1)*h)))
def checks (r : Numbering T) (b h : ℕ) : Numbering (Check T b h) :=
  (cells b h).sum (equations.prod r)

def data (T : Type) [Field T] (b h : ℕ) :
    Outer.Array T b h ≃ₗ[T] Arr T (Outer.size b h) where
  toFun a i := atCell a ((cells b h).ix.symm i)
  invFun v j k i t := v ((cells b h).ix (j,k,i,t))
  left_inv a := by
    funext j k i t; dsimp only; rw [Equiv.symm_apply_apply]; rfl
  right_inv v := by
    exact funext fun i => congrArg v ((cells b h).ix.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def image (T : Type) [Field T] (b h : ℕ) :
    Outer.Image T b h ≃ₗ[T] Arr T (imageWidth b h) where
  toFun a i := atComponent a ((components b h).ix.symm i)
  invFun v j k t := v ((components b h).ix (j,k,t))
  left_inv a := by
    funext j k t; dsimp only; rw [Equiv.symm_apply_apply]; rfl
  right_inv v := by
    exact funext fun i => congrArg v ((components b h).ix.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unit (T : Type) [Field T] (b h : ℕ) (j : Fin (Outer.size b h)) :=
  (data T b h).symm (Pi.single j 1)

theorem cell_unit (T : Type) [Field T] (j : Fin (Outer.size b h)) (c : Cell b h) :
    atCell (unit T b h j) c = if j.val = ((cells b h).ix c).val then 1 else 0 := by
  let i : Fin (Outer.size b h) := (cells b h).ix c
  change (Pi.single j 1 : Arr T (Outer.size b h)) i = if j.val = i.val then 1 else 0
  simp only [Pi.single_apply,Fin.ext_iff,eq_comm]

theorem expand (a : Outer.Array T b h) :
    ∑ j, data T b h a j • unit T b h j = a := by
  apply (data T b h).injective
  rw [map_sum]
  simp only [map_smul,unit,LinearEquiv.apply_symm_apply]
  funext i; simp [Finset.sum_apply,Pi.single_apply]

theorem apply_sum (L : Outer.Array T b h →ₗ[T] T) (a : Outer.Array T b h) :
    ∑ j, L (unit T b h j) * data T b h a j = L a := by
  calc
    _ = L (∑ j, data T b h a j • unit T b h j) := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [expand]

end
end HardRank.Start

#print axioms HardRank.Start.apply_sum
