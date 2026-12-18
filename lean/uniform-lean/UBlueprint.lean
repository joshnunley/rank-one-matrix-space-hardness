import NetworkLayout

/- Network.split uses a chosen overlap. Parameterize that comparison so the
   replacement proof applies to a computed overlap. All other fields, paths,
   lift and short maps are the existing ones. -/
open Shortening TableCode
noncomputable section
namespace HardRank.Split
variable {K V G U I J P N E : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup G] [Module K G] [AddCommGroup U] [Module K U] {d t len cap : ℕ} {μ : ℝ}
    (D : Network K V G N E) (O : Observation K V U d t)

abbrev Comparisons := ∀ (n : N) (i j : K),
  Overlap (O.read (D.tag n) i) (O.read (D.tag n) j)

variable (C : Comparisons D O)

def program : Program K (U × G) G (N × K) (Network.Compare K N E) (Network.Guard K N) :=
  { D.split O with
    output := fun e b => match e with
      | .inl (n,i,j) => if b then (C n i j).right else (C n i j).left
      | .inr (e,i) => if b then LinearMap.id else D.short O e i }

theorem extend (x : N → V) (h : D.Valid x) :
    Consistent (program D O C).system (D.lift O x) := by
  apply ((program D O C).valid _).mpr
  refine ⟨(((D.split O).valid _).mp (D.extend O x h)).1,?_⟩
  rintro (⟨n,i,j⟩|⟨e,i⟩)
  · exact (C n i j).agree (x n)
  exact (D.intertwine O e i (x (D.src e))).trans
    (congrArg (O.read (D.tag (D.dst e)) i) (h.2 e))

theorem decoded (n : N) (i j : K) :
    let Z := C n i j
    let g := D.tag n
    (Z.decode ∘ Z.left) ∘ O.pad g i = (O.family g).pair i j ∧
    (Z.decode ∘ Z.right) ∘ O.pad g j = (O.family g).pair j i := by
  intro Z g
  constructor
  · funext a
    obtain ⟨x,rfl⟩ := (O.family g).onto a
    simp only [Function.comp_apply,Observation.pad_see,g,Overlap.decode_left]
    ext z
    unfold Polar.Family.pair
    change (∃ w, O.read g i w = O.read g i x ∧ O.read g j w = O.read g j z) ↔ _
    simp only [Observation.eq_read]; rfl
  · funext a
    obtain ⟨x,rfl⟩ := (O.family g).onto a
    simp only [Function.comp_apply,Observation.pad_see,g,Overlap.decode_right]
    ext z
    unfold Polar.Family.pair
    change (∃ w, O.read g j w = O.read g j x ∧ O.read g i w = O.read g i z) ↔ _
    simp only [Observation.eq_read]; rfl

def block (n : N) : Block K V G d t (program D O C).system where
  R := O.family (D.tag n)
  index i := (n,i)
  pad := O.pad (D.tag n)
  valid := fun i => ⟨((n,i),false),rfl,rfl⟩
  compare := by
    intro i j _
    let z := C n i j
    exact ⟨z.decode ∘ z.left,z.decode ∘ z.right,⟨.inl (n,i,j),rfl,rfl,z.decode,rfl,rfl⟩,
      decoded D O C n i j⟩

theorem view (n : N) (i : K) (x : V) :
    (block D O C n).view i x = O.read (D.tag n) i x := O.pad_see _ _ _

theorem test (n : N) : Tests (block D O C n) (fun x => D.guard n (D.tag n x)) := by
  intro i
  refine ⟨fun a => D.guard n a.2,⟨((n,i),true),rfl,rfl⟩,fun x => ?_⟩
  rw [view]; rfl

theorem send (e : E) :
    Sends (block D O C (D.src e)) (block D O C (D.dst e)) (D.action e) := by
  intro i
  refine ⟨D.short O e i,id,⟨.inr (e,i),rfl,rfl,id,rfl,rfl⟩,?_,rfl⟩
  funext x
  rw [Function.comp_apply,Function.comp_apply,view,view,D.intertwine]

theorem path {s z : N} {f : V → V} {k : ℕ} (h : D.Trace s z f k) :
    Route (block D O C s) (block D O C z) f k := by
  induction h with
  | start => exact .start
  | next e _ ih => exact .next ih (send D O C e)
  | back e he _ ih =>
    have hs := send D O C e
    rw [he] at hs; exact .back ih hs

variable {D} {H : Program K V G I J P}

def layout (B : D.Blueprint H len) : Layout K G d t len (program D O C).system H.system where
  base i := block D O C (B.base i)
  covers := by
    rintro ⟨z,i⟩
    obtain ⟨u,f,k,hk,ht⟩ := B.cover z
    exact ⟨u,_,f,k,i,hk,path D O C ht,rfl⟩
  guards := by
    rintro _ _ ⟨p,rfl,rfl⟩
    obtain ⟨z,k,hk,ht,hg⟩ := B.check p
    exact ⟨_,k,hk,path D O C ht,hg ▸ test D O C z⟩
  comparisons := by
    intro j
    obtain ⟨z,hz⟩ := B.meet j
    obtain ⟨u,hu,hl⟩ := hz false
    obtain ⟨v,hv,hr⟩ := hz true
    exact ⟨_,_,_,u,v,id,hu,hv,path D O C hl,path D O C hr,rfl,rfl⟩

theorem replace [Fintype K] {q : ℕ} [CharP K q]
    (B : D.Blueprint H len) (hr : Room K q d t cap μ) :
    Transport.Replacement (program D O C).system H.system len cap μ := by
  refine ⟨⟨K,G,inferInstance,inferInstance,inferInstance,inferInstance,q,d,t,inferInstance,hr,
    ⟨layout O C B⟩⟩,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := B.forward x hx
  exact ⟨D.lift O y,extend D O C y hy⟩

end HardRank.Split
#print axioms HardRank.Split.replace
