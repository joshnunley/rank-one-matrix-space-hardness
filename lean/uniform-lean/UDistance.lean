import UPrint
import PolynomialGap

/- The standalone uniform distance-to-rank reduction. -/
noncomputable section
namespace HardRank
open Matrix DistanceRank Outer.Parameters
variable {F : Type} [Field F] [Finite F] {w : ℕ} {ε : ℝ}

/-- Dense parity check input. The row count can be zero. The side and
    distance threshold are at least two and one respectively. -/
structure CheckInput (F : Type) where
  n : ℕ
  r : ℕ
  t : ℕ
  H : Matrix (Fin r) (Fin n) F
  hn : 1 < n
  ht : 0 < t

namespace CheckInput

def data (x : CheckInput F) : V :=
  .pair (.pair (.num x.n) (.pair (.num x.r) (.num x.t))) ((numbering F).mat x.H)

omit [Field F] in
theorem data_inj : Function.Injective (data (F:=F)) := by
  rintro ⟨n,r,t,H,hn,ht⟩ ⟨n',r',t',H',hn',ht'⟩ h
  simp only [data,V.pair.injEq,V.num.injEq] at h
  obtain ⟨⟨rfl,rfl,rfl⟩,h⟩ := h
  have e : H = H' := by
    ext i j
    have e := congrFun (V.tab_inj (congrFun (V.tab_inj h) i)) j
    exact (numbering F).num_inj (V.num.inj e)
  subst H'; rfl

def degree (x : CheckInput F) := Nat.clog (Nat.card F) (x.n*x.n+1)

/-- The conclusion holds on all check inputs. In particular no minimum
    distance or nontriviality assumption is needed. The full-rank alternative
    permits us to replace the zero solution space by the identity line. -/
def Transfer (enc : F ↪ (Fin w → Bool)) (x : CheckInput F) (out : V) : Prop :=
  ∃ (d : ℕ) (B : Fin d → Square F x.n),
    out = dense enc B ∧ 0 < d ∧ LinearIndependent F B ∧
    let L := Submodule.span F (Set.range B)
    (∀ v, x.H *ᵥ v = 0 → v ≠ 0 → wt v ≤ x.t → ∃ M ∈ L, M.rank = 1) ∧
    (∀ M ∈ L, M ≠ 0 → M.rank = x.n ∨
      ∃ v, x.H *ᵥ v = 0 ∧ v ≠ 0 ∧ wt v ≤ 2 * x.degree * x.t * M.rank)

theorem transfer_can (enc : F ↪ (Fin w → Bool)) :
    ∃ out, Can (View.raw data) out ∧ ∀ x, Transfer enc x (out x) := by
  let A : View (CheckInput F) := View.raw data
  have hn : NatCan A CheckInput.n := A.arg.left.left
  have hr : NatCan A CheckInput.r := A.arg.left.right.left
  have ht : NatCan A CheckInput.t := A.arg.left.right.right
  have hh : Mat A (fun _ => numbering F) CheckInput.H := A.arg.right
  obtain ⟨k,R,hk,hR,hs⟩ := Orbit.uniform_transfer hn hr ht
    (fun x => Nat.zero_lt_of_lt x.hn) CheckInput.ht hh
  refine ⟨_,Elim.can_print enc hk hn hR,?_⟩
  intro x
  obtain ⟨d,B,he,hd,hi,hl,hu⟩ := Elim.print_ok enc (R x) x.hn
  refine ⟨d,B,he,hd,hi,?_,?_⟩
  · intro v hv hv0 hw
    obtain ⟨z,hz,h1⟩ := (hs x).1 v hv hv0 hw
    exact ⟨_,hl _ hz,h1⟩
  intro M hm hne
  exact (hu M hm hne).imp_right (fun h => (hs x).2 M h hne)

/-- No hypothesis about constructing the input, choosing a field extension,
    elimination or the gap. Cost includes all the printed generators. -/
theorem uniform (enc : F ↪ (Fin w → Bool)) :
    ∃ (p : Prog) (time : Budget), ∀ x : CheckInput F,
      (p.run x.data).2 ≤ time.eval x.data.bits.length ∧ Transfer enc x (p.run x.data).1 := by
  obtain ⟨out,⟨p,hp,t,ht⟩,h⟩ := transfer_can enc
  exact ⟨p,t,fun x => ⟨by rw [V.length_bits]; exact ht x,by
    have e : (p.run x.data).1 = out x := hp x
    rw [e]; exact h x⟩⟩

def Gap (ε : ℝ) (z : Instance) (x : CheckInput F) :=
  2 * (x.degree : ℝ) ≤ (x.n : ℝ)^(ε/2) ∧ DistanceGap (LinearMap.ker x.H.mulVecLin) x.t ε (Sat z)

omit [Finite F] in
theorem Transfer.gap {enc : F ↪ (Fin w → Bool)} {x : CheckInput F} {out : V}
    (h : Transfer enc x out) (he : 0 < ε) (hu : ε < 1) {z : Instance} (hg : Gap ε z x) :
    ∃ (d : ℕ) (B : Fin d → Square F x.n), out = dense enc B ∧ Solves ε z B := by
  obtain ⟨d,B,e,hd,hi,hy,hn⟩ := h
  refine ⟨d,B,e,solves_of_sep hu x.hn hd hi ⟨?_,?_⟩⟩
  · intro hs
    obtain ⟨v,hv,hv0,hw⟩ := hg.2.1 hs
    exact hy v hv hv0 hw
  intro hs M hm hne
  have hx : (1:ℝ) < (x.n:ℝ) := by exact_mod_cast x.hn
  rcases hn M hm hne with hr | ⟨v,hv,hv0,hw⟩
  · rw [hr]; exact Real.rpow_lt_self_of_one_lt hx (by linarith)
  by_contra! hle
  apply (hg.2.2 hs v hv hv0).not_ge
  have hdeg := hg.1
  calc
    (wt v:ℝ) ≤ 2 * (x.degree:ℝ) * x.t * M.rank := by exact_mod_cast hw
    _ ≤ (x.n:ℝ)^(ε/2) * x.t * (x.n:ℝ)^(1-ε) := by gcongr
    _ = (x.t:ℝ) * (x.n:ℝ)^(1-ε/2) := by
      rw [show 1-ε/2 = ε/2+(1-ε) by ring,Real.rpow_add (by linarith : (0:ℝ) < x.n)]
      ring

end CheckInput

/-- The outstanding source construction for the ordinary basis problem.
    The matrix is allowed to depend on the entire formula. -/
def DistanceSource (F : Type) [Field F] [Finite F] (ε : ℝ) :=
  ∃ x : Instance → CheckInput F, Can inputs (fun z => (x z).data) ∧
    ∀ z, CheckInput.Gap ε z (x z)

theorem of_distance (enc : F ↪ (Fin w → Bool)) (he : 0 < ε) (hu : ε < 1)
    (src : DistanceSource F ε) : Explicit enc ε := by
  obtain ⟨x,hx,hg⟩ := src
  obtain ⟨out,ho,h⟩ := CheckInput.transfer_can enc
  have a : Access (View.raw CheckInput.data) inputs x := ⟨hx.size,hx⟩
  obtain ⟨p,hp,t,ht⟩ := ho.pull a
  refine ⟨p,t,fun z => ⟨by rw [V.length_bits]; exact ht z,(x z).n,?_⟩⟩
  have e : (p.run (source z)).1 = out (x z) := hp z
  rw [e]
  exact (h (x z)).gap he hu (hg z)

end HardRank
#print axioms HardRank.CheckInput.data_inj
#print axioms HardRank.CheckInput.uniform
#print axioms HardRank.of_distance
