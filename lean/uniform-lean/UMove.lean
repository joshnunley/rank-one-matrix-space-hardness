import UStack

namespace HardRank.Stack

def clear (r : Reg) := Code.loop r .full (pop r)

theorem clear_all (r : Reg) (P : Word → Store)
    (get : ∀ x, (P x).get r = x)
    (put : ∀ x b, (P (b::x)).change Op.pop.edit r = P x)
    (x : Word) : Runs (clear r) (P x) (P []) (2*x.length+1) := by
  induction x with
  | nil => exact Runs.done (by rw [get]; rfl)
  | cons b x ih =>
    have hp : Runs (pop r) (P (b::x)) (P x) 1 := by
      have h := Runs.edit (s:=P (b::x)) r .pop
      rw [put] at h
      exact h
    exact (Runs.step (by rw [get]; rfl) hp ih).le (by simp; omega)

def move (r s : Reg) := Code.loop r .full
  (.test r .one (pop r ;;ₛ push s true) (pop r ;;ₛ push s false))

theorem move_all (r s : Reg) (P : Word → Word → Store)
    (get : ∀ x y, (P x y).get r = x)
    (put : ∀ x y b, ((P (b::x) y).change Op.pop.edit r).change (Op.push b).edit s = P x (b::y))
    (x y : Word) : Runs (move r s) (P x y) (P [] (x.reverse ++ y)) (4*x.length+1) := by
  induction x generalizing y with
  | nil => exact Runs.done (by rw [get]; rfl)
  | cons b x ih =>
    have hp : Runs (pop r ;;ₛ push s b) (P (b::x) y) (P x (b::y)) 2 := by
      have h := (Runs.edit (s:=P (b::x) y) r .pop).seq (Runs.edit s (.push b))
      rw [put] at h
      exact h
    have he : Runs (.test r .one (pop r ;;ₛ push s true) (pop r ;;ₛ push s false))
        (P (b::x) y) (P x (b::y)) 3 := by
      cases b
      · exact .no (by rw [get]; rfl) hp
      · exact .yes (by rw [get]; rfl) hp
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (Runs.step (by rw [get]; rfl) he (ih _)).le (by simp; omega)

def spread (r s t : Reg) := Code.loop r .full
  (.test r .one (pop r ;;ₛ push s true ;;ₛ push t true)
    (pop r ;;ₛ push s false ;;ₛ push t false))

theorem spread_all (r s t : Reg) (P : Word → Word → Word → Store)
    (get : ∀ x y z, (P x y z).get r = x)
    (put : ∀ x y z b, (((P (b::x) y z).change Op.pop.edit r).change (Op.push b).edit s).change
      (Op.push b).edit t = P x (b::y) (b::z))
    (x y z : Word) : Runs (spread r s t) (P x y z)
      (P [] (x.reverse ++ y) (x.reverse ++ z)) (5*x.length+1) := by
  induction x generalizing y z with
  | nil => exact Runs.done (by rw [get]; rfl)
  | cons b x ih =>
    have hp : Runs (pop r ;;ₛ push s b ;;ₛ push t b) (P (b::x) y z) (P x (b::y) (b::z)) 3 := by
      have h := (Runs.edit (s:=P (b::x) y z) r .pop).seq
        ((Runs.edit s (.push b)).seq (Runs.edit t (.push b)))
      rw [put] at h
      exact h
    have he : Runs (.test r .one (pop r ;;ₛ push s true ;;ₛ push t true)
        (pop r ;;ₛ push s false ;;ₛ push t false))
        (P (b::x) y z) (P x (b::y) (b::z)) 4 := by
      cases b
      · exact .no (by rw [get]; rfl) hp
      · exact .yes (by rw [get]; rfl) hp
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (Runs.step (by rw [get]; rfl) he (ih _ _)).le (by simp; omega)

end HardRank.Stack

#print axioms HardRank.Stack.spread_all
