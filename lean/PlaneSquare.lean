import MatchedMoves
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Transport
open Move

variable {A B E D U V P W : Type}

/-- A side of a coordinate rectangle. Its two downward maps
commute with evaluation at the appropriate corners when defined. -/
structure Side (P A B W : Type) (va : A → W) (vb : B → W) (u v : P → W) where
  L : Type
  finite : Fintype L
  line : Move P L
  plane : Move L P
  start : Move L A
  back : Move A L
  finish : Move L B
  revPlane : ∀ y z, line.run y = some z ↔ plane.run z = some y
  revStart : ∀ z a, start.run z = some a ↔ back.run a = some z
  atStart : ∀ y z a, line.run y = some z → start.run z = some a → va a = u y
  atEnd : ∀ y z b, line.run y = some z → finish.run z = some b → vb b = v y

attribute [instance] Side.finite

namespace Side
variable {va : A → W} {vb : B → W} {u v : P → W} (s : Side P A B W va vb u v)

def go := s.back ≫ₘ s.finish

def ok (y : P) := ∃ z, s.line.run y = some z ∧ (∃ a, s.start.run z = some a) ∧
    ∃ b, s.finish.run z = some b

theorem lift {x : A} {y : P} (he : (s.back ≫ₘ s.plane).run x = some y) : va x = u y := by
  cases h : s.back.run x with
  | none => simp [Move.thenDo,h] at he
  | some z =>
    have hp : s.plane.run z = some y := by simpa [Move.thenDo,h] using he
    exact s.atStart y z x ((s.revPlane _ _).mpr hp) ((s.revStart _ _).mpr h)

theorem along (hi : Function.Injective va) {x : A} {y : P} (h : s.ok y) (hx : va x = u y) :
    ∃ b, s.go.run x = some b ∧ vb b = v y := by
  obtain ⟨z,hz,⟨a,ha⟩,b,hb⟩ := h
  have he := hi ((s.atStart y z a hz ha).trans hx.symm)
  subst a
  exact ⟨b,by simp [go,Move.thenDo,(s.revStart _ _).mp ha,hb],s.atEnd y z b hz hb⟩

variable [Fintype P]

def charge := s.line.loss + (s.start.loss + s.finish.loss)

theorem good : Works s.ok s.charge := side s.line s.start s.finish
end Side

/-- The four sides certify that both routes yield the same marked
label, including the case of repeated coordinate values. -/
theorem square [Fintype P] [Fintype E] [Fintype A]
    {va : A → W} {vb : B → W} {vu : U → W} {vv : V → W}
    {a b u v : P → W}
    (ha : Function.Injective va) (hb : Function.Injective vb)
    (hu : Function.Injective vu) (hv : Function.Injective vv)
    (s : Side P A U W va vu a u) (t : Side P U B W vu vb u b)
    (r : Side P A V W va vv a v) (q : Side P V B W vv vb v b)
    (pre : Move E A) (post : Move B D) :
    (pre ≫ₘ (s.go ≫ₘ t.go) ≫ₘ post).gap (pre ≫ₘ (r.go ≫ₘ q.go) ≫ₘ post) ≤
      s.back.loss + s.plane.loss + ((s.charge + t.charge) + (r.charge + q.charge)) := by
  apply (sandwich _ _ _ _).trans
  apply rectangle _ _ s.back s.plane ((s.good.and t.good).and (r.good.and q.good))
  intro x y he hg
  have h := s.lift he
  obtain ⟨i,hi,hui⟩ := s.along ha hg.1.1 h
  obtain ⟨j,hj,hvj⟩ := r.along ha hg.2.1 h
  obtain ⟨b₁,h₁,hb₁⟩ := t.along hu hg.1.2 hui
  obtain ⟨b₂,h₂,hb₂⟩ := q.along hv hg.2.2 hvj
  have heq := hb (hb₁.trans hb₂.symm)
  simp [Move.thenDo,hi,hj,h₁,h₂,heq]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {ε : ℝ}

def meanLoss {A B : Ω → Type} [∀ x, Fintype (A x)] (f : ∀ x, Move (A x) (B x)) :=
  𝔼 x, (f x).loss

/-- Compose a sequence of incidences whose expected failure counts
are bounded on the same probability space. No independence is needed. -/
inductive Walk (Ω : Type) [Fintype Ω] (ε : ℝ) :
    ∀ {A B : Ω → Type} [∀ x, Fintype (A x)] [∀ x, Fintype (B x)],
      (∀ x, Move (A x) (B x)) → ℕ → Prop
  | empty (A : Ω → Type) [∀ x, Fintype (A x)] : Walk Ω ε (fun x => stay (A x)) 0
  | step {A B C : Ω → Type} [∀ x, Fintype (A x)] [∀ x, Fintype (B x)] [∀ x, Fintype (C x)]
      (f : ∀ x, Move (A x) (B x)) (g : ∀ x, Move (B x) (C x)) {n : ℕ}
      (h : Walk Ω ε f n) (he : meanLoss g ≤ ε) : Walk Ω ε (fun x => f x ≫ₘ g x) (n+1)

omit [Nonempty Ω] in
theorem Walk.bound {A B : Ω → Type} [∀ x, Fintype (A x)] [∀ x, Fintype (B x)]
    {f : ∀ x, Move (A x) (B x)} {n : ℕ} (h : Walk Ω ε f n) : meanLoss f ≤ n*ε := by
  induction h with
  | empty => simp [meanLoss,loss,failed,stay]
  | step f g _ he ih =>
    have ht := expect_le_expect (s:=univ) fun x _ => loss_comp (f x) (g x)
    rw [expect_add_distrib] at ht
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ht.trans (add_le_add ih he)

/-- Data for one swap at a sampled source and destination. -/
structure Window (E D : Type) where
  P : Type
  A : Type
  B : Type
  U : Type
  V : Type
  W : Type
  fp : Fintype P
  fa : Fintype A
  va : A ↪ W
  vb : B ↪ W
  vu : U ↪ W
  vv : V ↪ W
  a : P → W
  b : P → W
  u : P → W
  v : P → W
  s : Side P A U W va vu a u
  t : Side P U B W vu vb u b
  r : Side P A V W va vv a v
  q : Side P V B W vv vb v b
  pre : Move E A
  post : Move B D

attribute [instance] Window.fp Window.fa

namespace Window

def first (w : Window E D) := w.pre ≫ₘ (w.s.go ≫ₘ w.t.go) ≫ₘ w.post
def last (w : Window E D) := w.pre ≫ₘ (w.r.go ≫ₘ w.q.go) ≫ₘ w.post

variable {X Y : Ω → Type} [∀ x, Fintype (X x)] (w : ∀ x, Window (X x) (Y x))

omit [Nonempty Ω] in
theorem expected
    (h₁ : meanLoss (fun x => (w x).s.back) ≤ ε) (h₂ : meanLoss (fun x => (w x).s.plane) ≤ ε)
    (h₃ : meanLoss (fun x => (w x).s.line) ≤ ε) (h₄ : meanLoss (fun x => (w x).s.start) ≤ ε)
    (h₅ : meanLoss (fun x => (w x).s.finish) ≤ ε) (h₆ : meanLoss (fun x => (w x).t.line) ≤ ε)
    (h₇ : meanLoss (fun x => (w x).t.start) ≤ ε) (h₈ : meanLoss (fun x => (w x).t.finish) ≤ ε)
    (h₉ : meanLoss (fun x => (w x).r.line) ≤ ε) (h₁₀ : meanLoss (fun x => (w x).r.start) ≤ ε)
    (h₁₁ : meanLoss (fun x => (w x).r.finish) ≤ ε) (h₁₂ : meanLoss (fun x => (w x).q.line) ≤ ε)
    (h₁₃ : meanLoss (fun x => (w x).q.start) ≤ ε) (h₁₄ : meanLoss (fun x => (w x).q.finish) ≤ ε) :
    (𝔼 x, (w x).first.gap (w x).last) ≤ 14*ε := by
  have h := expect_le_expect (s:=univ) fun x _ => square
    (w x).va.injective (w x).vb.injective (w x).vu.injective (w x).vv.injective
    (w x).s (w x).t (w x).r (w x).q (w x).pre (w x).post
  simp only [Side.charge,expect_add_distrib] at h
  unfold first last
  unfold meanLoss at *
  linarith only [h,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄]

end Window
end Transport
#print axioms Transport.Walk.bound
#print axioms Transport.Window.expected
