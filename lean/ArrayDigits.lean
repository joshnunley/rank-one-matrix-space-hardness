import ArrayProjection
open AxisFit Transport Shortening Finset Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {T : Type} [Field T] {s B w h : ℕ}

def rows (s B : ℕ) : Fin (s*(B+1)) ≃ Fin s × Fin (B+1) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin])

def parts (c : Bool) (a : Label T s B w) (r i : ℕ) : T[X] :=
  if hr : r < s*(B+1) then
    if hi : i < B+1 then
      let j := rows s B ⟨r,hr⟩
      orient c a j.1 j.2 ⟨i,hi⟩
    else 0
  else 0

theorem part_val (c : Bool) (a : Label T s B w) (r : Fin (s*(B+1))) (i : Fin (B+1)) :
    parts c a r i = orient c a (rows s B r).1 (rows s B r).2 i := by
  simp only [parts,dif_pos r.isLt,dif_pos i.isLt,Fin.eta]

theorem part_unique (c : Bool) (a b : Label T s B w)
    (he : ∀ j < s*(B+1), ∀ i < B+1, parts c a j i = parts c b j i) : a = b := by
  have ht (j : Fin s) (k i : Fin (B+1)) :
      orient c a j k i = orient c b j k i := by
    obtain ⟨r,hr⟩ := (rows s B).surjective (j,k)
    have h := he r r.isLt i i.isLt
    rw [part_val,part_val,hr] at h
    exact h
  funext j k i
  apply unroll_inj
  cases c
  · exact ht j k i
  · exact ht j i k

theorem part_output (hw : 0 < w) (c : Bool) (a : Label T s B w) (t : T)
    (r : Fin (s*(B+1))) :
    Jet.substAt (node h t) (B+1) (parts c a r) =
      unroll T _ (output h c t a (rows s B r).1 (rows s B r).2) := by
  rw [section_out hw,subst_eq]
  simp only [part_val,sectionAt]

def digits (hw : 0 < w) (c : Bool) (P : Label T s B w → Prop) :
    Digits P (fun t => output (T:=T) (s:=s) (B:=B) (w:=w) h c t) (s*(B+1)) (B+1) w h where
  digit := parts c
  degree := by
    intro a _ j hj i hi
    rw [part_val c a ⟨j,hj⟩ ⟨i,hi⟩]
    cases c <;> exact unroll_nat hw _
  unique := fun a _ b _ he => part_unique c a b he
  evaluate := by
    intro a _ b _ t he r hr
    change Jet.substAt (node h t) (B+1) (parts c a r) =
      Jet.substAt (node h t) (B+1) (parts c b r)
    rw [part_output hw c a t (⟨r,hr⟩ : Fin (s*(B+1))),he,
      part_output hw c b t (⟨r,hr⟩ : Fin (s*(B+1)))]

def Padded (a : Label T s B w) := ∀ j k i, i ≠ 0 → a j k i = 0
def SparsePoint (a : Label T s B w) := ∀ j k i, k ≠ 0 ∨ i ≠ 0 → a j k i = 0

theorem padded_inj (hw : 0 < w) {a b : Label T s B w} (ha : Padded a) (hb : Padded b)
    (he : input (T:=T) h a = input (T:=T) h b) : a = b := by
  funext j k i
  by_cases hi : i = 0
  · subst i
    apply unroll_inj
    change cell a j k 0 = cell b j k 0
    rw [← cell_in (h:=h) hw,he,cell_in hw]
  rw [ha _ _ _ hi,hb _ _ _ hi]

theorem point_inj {a b : Label T s B w} (ha : SparsePoint a) (hb : SparsePoint b)
    (he : pointValue a = pointValue b) : a = b := by
  funext j k i
  by_cases h : k ≠ 0 ∨ i ≠ 0
  · rw [ha _ _ _ h,hb _ _ _ h]
  push Not at h
  rw [h.1,h.2]
  exact unroll_inj (congrFun he j)

end Outer
#print axioms Outer.digits
#print axioms Outer.padded_inj
