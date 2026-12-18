import UNamed
namespace HardRank.Named
open Outer.Penalty
open scoped Classical
noncomputable section

def key (w : List Bool) := V.pair (.num w.length) (V.word w)
def digit (w : List Bool) (i : ℕ) := (V.list ((w.map V.bit).drop i)).left.value

theorem digit_get (w : List Bool) (i : ℕ) (hi : i < w.length) :
    digit w i = (w[i]).toNat := by
  simp [digit,List.drop_eq_getElem_cons (show i < (w.map V.bit).length by simpa),
    V.list,V.bit]

theorem keyEq {X : Type} {A : View X} {v w : X → List Bool}
    (hv : Can A (fun x => key (v x))) (hw : Can A (fun x => key (w x))) :
    Test A (fun x => v x = w x) := by
  have h1 : NatCan A (fun x => (v x).length) := hv.left
  have h2 : NatCan A (fun x => (w x).length) := hw.left
  have hs : Test A (fun x => ∀ i, i < (v x).length → digit (v x) i = digit (w x) i) := by
    apply Test.ball h1
    intro Y B u i a hi _
    exact Test.eq (Can.drop (l:=fun y => (v (u y)).map V.bit) (hv.right.pull a) hi).left.value
      (Can.drop (l:=fun y => (w (u y)).map V.bit) (hw.right.pull a) hi).left.value
  apply ((Test.eq h1 h2).and hs).cong
  intro x
  constructor
  · rintro ⟨e,h⟩
    apply List.ext_getElem e
    intro i hi hi'
    have he := h i hi
    rw [digit_get _ _ hi,digit_get _ _ hi'] at he
    cases h3 : (v x)[i] <;> cases h4 : (w x)[i] <;> simp_all
  · intro e; simp [e]

def input (C : Named) := V.pair (.num C.m)
  (.pair (.tab (fun i => .bit (C.active i)))
    (.tab (fun j => .pair (key (C.name j)) (.bit (C.sign j)))))

theorem input_inj : Function.Injective input := by
  rintro ⟨m,a,n,s⟩ ⟨m',a',n',s'⟩ e
  simp only [input,V.pair.injEq,V.num.injEq] at e
  obtain ⟨rfl,h1,h2⟩ := e
  have h3 := V.tab_inj h2
  have he (x y : Bool) (h : V.bit x = V.bit y) : x = y := by
    cases x <;> cases y <;> simp_all [V.bit]
  have ha : a = a' := funext fun i => he _ _ (congrFun (V.tab_inj h1) i)
  have hn : n = n' := funext fun j => V.word_inj (V.pair.inj (V.pair.inj (congrFun h3 j)).1).2
  have hs : s = s' := funext fun j => he _ _ (V.pair.inj (congrFun h3 j)).2
  rw [ha,hn,hs]

variable {X : Type} {A : View X} {C : X → Named} (h : Can A (fun x => (C x).input))
include h

theorem rows : NatCan A (fun x => (C x).m) := h.left

theorem slots : NatCan A (fun x => (C x).m * 3) := (rows h).mul (A.lit 3)

theorem live (i : (x : X) → Fin (C x).m) (hi : NatCan A fun x => (i x).val) :
    BitCan A (fun x => (C x).active (i x)) :=
  Can.tab_get (e:=fun x j => V.bit ((C x).active j)) h.right.left i hi

theorem lit (i : (x : X) → Fin ((C x).m * 3)) (hi : NatCan A fun x => (i x).val) :
    Can A (fun x => key ((C x).name (i x))) ∧ BitCan A (fun x => (C x).sign (i x)) := by
  have hv := Can.tab_get (e:=fun x j => V.pair (key ((C x).name j)) (.bit ((C x).sign j)))
    h.right.right i hi
  exact ⟨hv.left,hv.right⟩

omit h in
theorem pos (i : (x : X) → Fin (C x).m) (hi : NatCan A fun x => (i x).val) (k : Fin 3) :
    NatCan A (fun x => ((C x).atPos (i x) k).val) :=
  (Elem.pair (s:=fun _ => Numbering.fin 3) (A.lit 3) (Elem.ofFin i hi)
    (Elem.const A (Numbering.fin 3) k)).idx

end
end HardRank.Named

#print axioms HardRank.Named.input_inj
#print axioms HardRank.Named.keyEq
