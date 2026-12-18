import Substitute
open AxisFit Transport Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace Outer
variable {R T I : Type} [Nonempty R] {n b : ℕ}

def cube : ∀ n, (Fin n → R) → Cube R n
  | 0, _ => ()
  | n+1, f => (f 0,cube n (fun i => f i.succ))

theorem coord_cube (f : Fin n → R) (i : Fin n) : coord n i (cube n f) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => f j.succ) i

theorem moves_of_agreement {K : Type} [Field K] (S : Set ℕ) (x y : Cube K n)
    (h : ∀ i < n, i ∉ S → coord n i x = coord n i y) : Moves S x y := by
  have aux (s : Finset ℕ) (hs : ∀ i ∈ s, i ∈ S) :
      ∃ z, Moves S x z ∧ ∀ i < n, coord n i z =
        if i ∈ s then coord n i y else coord n i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,.refl _,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨z,hz,he⟩ := ih fun j hj => hs j (mem_insert_of_mem hj)
      refine ⟨_,.step i (hs i (mem_insert_self _ _)) (coord n i y) hz,?_⟩
      intro j hj
      by_cases hh : j = i
      · subst j
        rw [coord_set hj,if_pos (mem_insert_self _ _)]
      rw [coord_other hh,he _ hj]
      simp [hh]
  obtain ⟨z,hz,he⟩ := aux ((range n).filter (· ∈ S)) fun i hi => (mem_filter.mp hi).2
  have heq : z = y := by
    apply cube_ext
    intro i hi
    rw [he i hi]
    by_cases hm : i ∈ S
    · rw [if_pos (mem_filter.mpr ⟨mem_range.mpr hi,hm⟩)]
    · simp [hm,h i hi hm]
  exact heq ▸ hz

/-- Each variable uses b digits. The three copies live on disjoint blocks. -/
structure Address (T I : Type) (b : ℕ) where
  symbols : Fin b ↪ T
  word : I ↪ (Fin b → Fin b)
  pos : Fin 3 × Fin b ≃ Fin (3*b)

namespace Address
variable (E : Address T I b)

def box := univ.image E.symbols

theorem size : E.box.card = b := by
  unfold box
  rw [card_image_of_injective _ E.symbols.injective,card_univ,Fintype.card_fin]

def key (a : I) (j : Fin b) := E.symbols (E.word a j)
def slot (x : Fin 3 → I) (i : Fin (3*b)) := E.key (x (E.pos.symm i).1) (E.pos.symm i).2
def outside (c : Fin 3) : Set ℕ := {i | ∃ hi : i < 3*b, (E.pos.symm ⟨i,hi⟩).1 ≠ c}

theorem key_inj : Function.Injective E.key := by
  intro a b he
  exact E.word.injective (funext fun i => E.symbols.injective (congrFun he i))

theorem slot_inj : Function.Injective E.slot := by
  intro x y h
  funext i
  apply E.key_inj
  funext j
  simpa only [slot,Equiv.symm_apply_apply] using congrFun h (E.pos (i,j))

theorem slot_mem (x : Fin 3 → I) (i : Fin (3*b)) : E.slot x i ∈ E.box :=
  mem_image.mpr ⟨_,mem_univ _,rfl⟩

def triple (a b c : I) : Fin 3 → I := ![a,b,c]

variable [Field T]

def index {K : Type} [Field K] (φ : T →+* K) (x : Fin 3 → I) :=
  cube (3*b) (fun i => φ (E.slot x i))

theorem moves {K : Type} [Field K] (φ : T →+* K) (c : Fin 3) (x y : Fin 3 → I)
    (he : x c = y c) : Moves (E.outside c) (E.index φ x) (E.index φ y) := by
  apply moves_of_agreement
  intro i hi hn
  have hc : (E.pos.symm ⟨i,hi⟩).1 = c := by_contra fun h => hn ⟨hi,h⟩
  change coord _ (⟨i,hi⟩ : Fin (3*b)).val _ = coord _ (⟨i,hi⟩ : Fin (3*b)).val _
  rw [index,index,coord_cube,coord_cube]
  simp only [slot,hc,he]

theorem at_index {K : Type} [Field K] (φ : T →+* K) (x : Fin 3 → I) (f : Poly T (3*b)) :
    atCube φ (E.index φ x) f = φ (eval (E.slot x) f) := by
  have h : atCube φ (E.index φ x) = φ.comp (eval (E.slot x)) := by
    apply ringHom_ext
    · intro a
      rw [atCube,eval₂Hom_C,RingHom.comp_apply,eval_C]
    intro i
    rw [atCube,eval₂Hom_X',index,coord_cube,RingHom.comp_apply,eval_X]
  exact DFunLike.congr_fun h f

end Address
end Outer
#print axioms Outer.Address.moves
#print axioms Outer.Address.at_index
