import BubbleOrder
open Finset AxisFit
open scoped Classical BigOperators
noncomputable section
namespace Transport
namespace Move
variable {A B D E : Type}

theorem ext {f g : Move A B} (he : ∀ a, f.run a = g.run a) : f = g := by
  cases f
  cases g
  congr
  exact funext he

theorem assoc (f : Move A B) (g : Move B D) (s : Move D E) :
    (f ≫ₘ g) ≫ₘ s = f ≫ₘ (g ≫ₘ s) := by
  apply ext
  intro a
  simp [thenDo, Option.bind_assoc]

@[simp] theorem stay_left (f : Move A B) : stay A ≫ₘ f = f := rfl

@[simp] theorem stay_right (f : Move A B) : f ≫ₘ stay B = f := by
  apply ext
  intro a
  simp [thenDo,stay]

@[simp] theorem stay_loss [Fintype A] : (stay A).loss = 0 := by
  simp [loss,failed,stay]

@[simp] theorem gap_self [Fintype A] (f : Move A B) : f.gap f = 0 := by
  simp [gap,differs]

def pass {X : Type} (L : X → Type) (x y : X) : Move (L x) (L y) :=
  if h : x = y then h ▸ stay (L x) else ⟨fun _ => none,by simp⟩

@[simp] theorem pass_self {X : Type} (L : X → Type) (x : X) : pass L x x = stay (L x) := by
  simp [pass]

end Move
open Move

variable {T : Type} [Nonempty T] {n : ℕ} {L : Cube T n → Type}

abbrev Steps (L : Cube T n → Type) := ℕ → ∀ x y, Move (L x) (L y)

/-- The explicit final target avoids changing the type of the result
when the order changes. All uses below identify it with the endpoint. -/
def trail (d : Steps L) : List ℕ → ∀ z : Pair T n, ∀ y, Move (L z.1) (L y)
  | [], z, y => pass L z.1 y
  | i::l, z, y => d i z.1 (flip i z).1 ≫ₘ trail d l (flip i z) y

theorem trail_append (d : Steps L) (l r : List ℕ) (z : Pair T n) (y : Cube T n)
    (u : Pair T n) (he : travel l z = u) :
    trail d (l ++ r) z y = trail d l z u.1 ≫ₘ trail d r u y := by
  subst u
  induction l generalizing z with
  | nil => simp [travel,trail]
  | cons i l ih =>
    simp only [List.cons_append,trail,travel,ih,assoc]

theorem trail_two (d : Steps L) (i j : ℕ) (z : Pair T n) (u : Cube T n)
    (he : (flip j (flip i z)).1 = u) :
    trail d [i,j] z u = d i z.1 (flip i z).1 ≫ₘ d j (flip i z).1 u := by
  subst u
  simp [trail]

theorem trail_fixed (d : Steps L) (l : List ℕ) (i : ℕ) (hi : i ∉ l)
    (w x y : Cube T n) (a : T) :
    trail d l (w,setCoord n i a x) y = trail d l (w,x) y := by
  induction l generalizing w x with
  | nil => rfl
  | cons j l ih =>
    have h : j ≠ i := fun he => hi (by simp [he])
    have hn : i ∉ l := fun he => hi (List.mem_cons_of_mem _ he)
    have hh : flip j (w,setCoord n i a x) =
        ((flip j (w,x)).1,setCoord n i a (flip j (w,x)).2) := by
      simp only [flip,coord_other h,set_comm h]
    rw [trail,trail,hh,ih hn]

variable [Fintype T] [∀ x, Fintype (L x)] {a : ℝ}

theorem trail_loss (d : Steps L)
    (hd : ∀ i < n, (𝔼 z : Pair T n, (d i z.1 (flip i z).1).loss) ≤ 2*a)
    (l : List ℕ) (hl : ∀ i ∈ l, i < n) :
    (𝔼 z, (trail d l z (travel l z).1).loss) ≤ l.length * (2*a) := by
  induction l with
  | nil => simp [trail,travel]
  | cons i l ih =>
    have h := expect_le_expect (s:=univ) fun (z : Pair T n) _ =>
      loss_comp (d i z.1 (flip i z).1) (trail d l (flip i z) (travel l (flip i z)).1)
    rw [expect_add_distrib,flip_avg i (fun z => (trail d l z (travel l z).1).loss)] at h
    simp only [trail,travel,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm _ (2*a)]
    exact h.trans (add_le_add (hd i (by exact hl i (by simp)))
      (ih fun j hj => hl j (List.mem_cons_of_mem i hj)))

def crossGap (d : Steps L) (i j : ℕ) (z : Pair T n) : ℝ :=
  (d i z.1 (flip i z).1 ≫ₘ d j (flip i z).1 (flip j (flip i z)).1).gap
    (d j z.1 (flip j z).1 ≫ₘ d i (flip j z).1 (flip j (flip i z)).1)

omit [Fintype T] in
theorem window_bound (d : Steps L) (p s : List ℕ) {i j : ℕ} (hne : i ≠ j)
    (z : Pair T n) (x : Cube T n) :
    (trail d (p ++ i::j::s) z x).gap (trail d (p ++ j::i::s) z x) ≤
      crossGap d i j (travel p z) := by
  let u := travel p z
  let y := flip j (flip i u)
  have h : travel [j,i] u = y := flip_comm hne u
  rw [trail_append d p _ z x u rfl,trail_append d p _ z x u rfl]
  change (trail d p z u.1 ≫ₘ trail d ([i,j] ++ s) u x).gap
    (trail d p z u.1 ≫ₘ trail d ([j,i] ++ s) u x) ≤ _
  rw [trail_append d [i,j] s u x y rfl,trail_append d [j,i] s u x y h,
    trail_two d i j u y.1 rfl,trail_two d j i u y.1 (congrArg Prod.fst h),
    ← assoc (trail d p z u.1) _ (trail d s y x),
    ← assoc (trail d p z u.1) _ (trail d s y x)]
  exact sandwich _ _ _ _

theorem trail_gap (d : Steps L) (ha : 0 ≤ a)
    (hd : ∀ i < n, ∀ j < n, i ≠ j → (𝔼 z, crossGap d i j z) ≤ 14*a)
    {l r : List ℕ} (h : Adjacent n l r) :
    (𝔼 z, (trail d l z z.2).gap (trail d r z z.2)) ≤ 14*a := by
  rcases h with rfl|⟨p,i,j,s,hi,hj,hne,rfl,rfl⟩
  · simp only [gap_self,Fintype.expect_const]
    positivity
  apply (expect_le_expect (s:=univ) fun z _ => window_bound d p s hne z z.2).trans
  rw [travel_avg]
  exact hd i hi j hj hne

end Transport
#print axioms Transport.trail_fixed
#print axioms Transport.trail_loss
#print axioms Transport.trail_gap
