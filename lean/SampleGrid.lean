import AxisPolynomial
open Polynomial Finset
open scoped Classical BigOperators
noncomputable section
namespace AxisFit

/-- The evaluation nodes and the interpolation nodes may be different.
Use the same coordinate order for both domains. -/
def Cube (T : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => T × Cube T n

@[implicit_reducible] def cubeFinite {T : Type} [Fintype T] : ∀ n, Fintype (Cube T n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd T (Cube T n) _ (cubeFinite n)

attribute [instance] cubeFinite

instance cubeInhabited {T : Type} [Nonempty T] (n : ℕ) : Nonempty (Cube T n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n ih => exact ⟨(Classical.arbitrary T, Classical.choice ih)⟩

variable {T K : Type} [Field K] {n m B D : ℕ}

def sample (v : T → K) : ∀ n, Cube T n → Cube K n
  | 0, _ => ()
  | n+1, z => (v z.1,sample v n z.2)

def low : ∀ n, ℕ → (Cube K n → K) → Prop
  | 0, _, _ => True
  | n+1, d, f => (∀ a : K, low n d (fun y => f (a,y))) ∧
    ∀ y : Cube K n, ∃ p : K[X], p.natDegree ≤ d ∧ ∀ a, eval a p = f (a,y)

theorem low_const (c : K) : low n D (fun _ => c) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => ih,fun _ => ⟨C c,by simp,by simp⟩⟩

theorem low_mono {f : Cube K n → K} (h : low n B f) (hb : B ≤ D) : low n D f := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun a => ih (h.1 a),?_⟩
    intro y
    obtain ⟨p,hp,he⟩ := h.2 y
    exact ⟨p,hp.trans hb,he⟩

theorem low_add {f g : Cube K n → K} (hf : low n B f) (hg : low n B g) :
    low n B (fun z => f z + g z) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun a => ih (hf.1 a) (hg.1 a),?_⟩
    intro y
    obtain ⟨p,hp,he⟩ := hf.2 y
    obtain ⟨q,hq,hh⟩ := hg.2 y
    exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),by simp [he,hh]⟩

theorem low_mul {f g : Cube K n → K} (hf : low n B f) (hg : low n D g) :
    low n (B+D) (fun z => f z * g z) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun a => ih (hf.1 a) (hg.1 a),?_⟩
    intro y
    obtain ⟨p,hp,he⟩ := hf.2 y
    obtain ⟨q,hq,hh⟩ := hg.2 y
    exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [he,hh]⟩

theorem low_sub {f g : Cube K n → K} (hf : low n B f) (hg : low n B g) :
    low n B (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using low_add hf (low_mul hg (low_const (D:=0) (-1)))

theorem low_sum {I : Type} (S : Finset I) (f : I → Cube K n → K)
    (h : ∀ i ∈ S, low n B (f i)) : low n B (fun z => ∑ i ∈ S, f i z) := by
  induction S using Finset.induction_on with
  | empty => simpa using (low_const (n:=n) (D:=B) (0:K))
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    exact low_add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable [Fintype T] [Nonempty T] {v : T → K}

def products (hv : Function.Injective v) (m B : ℕ) :
    ∀ n, Submodule K (Cube T n → Fin m → K)
  | 0 => ⊤
  | n+1 => (polynomialAxis hv m B).tensor (products hv m B n)

omit [Fintype T] [Nonempty T] in
theorem interpolation_low {S : Finset T} (hv : Function.Injective v) (hs : S.card = B+1)
    (Y : T → Cube K n → K) (hy : ∀ t, low n B (Y t)) :
    low (n+1) B (fun z => eval z.1 (Lagrange.interpolate S v (fun t => Y t z.2))) := by
  constructor
  · intro a
    have he (y : Cube K n) : eval a (Lagrange.interpolate S v (fun t => Y t y)) =
        ∑ t ∈ S, Y t y * eval a (Lagrange.basis S v t) := by
      change evalRingHom a _ = _
      rw [Lagrange.interpolate_apply,map_sum]
      simp
    change low n B (fun y => eval a (Lagrange.interpolate S v (fun t => Y t y)))
    simp_rw [he]
    exact low_sum S (fun t y => Y t y * eval a (Lagrange.basis S v t))
      (fun t _ => low_mul (hy t) (low_const (D:=0) _))
  intro y
  refine ⟨Lagrange.interpolate S v (fun t => Y t y),?_,fun _ => rfl⟩
  have hd := Lagrange.degree_interpolate_lt (fun t => Y t y) (hv.injOn (s:=↑S))
  rw [hs] at hd
  by_cases hz : Lagrange.interpolate S v (fun t => Y t y) = 0
  · rw [hz,natDegree_zero]; omega
  exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hz).mpr hd)

/-- Extend the fitted grid values to every point of the field. -/
theorem extend (hv : Function.Injective v) (hc : B+1 ≤ Fintype.card T)
    {f : Cube T n → Fin m → K} (hf : f ∈ products hv m B n) (j : Fin m) :
    ∃ g : Cube K n → K, low n B g ∧ ∀ x, g (sample v n x) = f x j := by
  induction n with
  | zero =>
    exact ⟨fun _ => f () j,trivial,fun x => by cases x; rfl⟩
  | succ n ih =>
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (n:=B+1) (s:=univ (α:=T)) (by rw [card_univ]; exact hc)
    change f ∈ (polynomialAxis hv m B).tensor (products hv m B n) at hf
    have he (t : T) := ih (hf.1 t)
    choose Y hy hy' using he
    refine ⟨_,interpolation_low hv hs Y hy,?_⟩
    rintro ⟨t,x⟩
    obtain ⟨p,hp,hp'⟩ := hf.2 x j
    rw [← hs] at hp
    have hid : p = Lagrange.interpolate S v (fun i => Y i (sample v n x)) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ hv.injOn hp
      intro i _
      rw [hy']
      exact hp' i
    change eval (v t) (Lagrange.interpolate S v (fun i => Y i (sample v n x))) = _
    rw [← hid]
    exact hp' t

#print axioms extend
end AxisFit
