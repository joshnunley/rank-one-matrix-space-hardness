import UController
namespace HardRank.Stack

namespace Machine
variable {d : ℕ}

def single (i : Fin d) (r : Reg) (a : Op) : Machine d where
  Label := Unit
  entry := ()
  code _ := .edit i r a none

def seq (P Q : Machine d) : Machine d where
  Label := P.Label ⊕ Q.Label
  entry := .inl P.entry
  code
    | .inl p => (P.code p).map (link Sum.inl (some (.inr Q.entry)))
    | .inr q => (Q.code q).map (link Sum.inr none)

def test (i : Fin d) (r : Reg) (f : Flag) (P Q : Machine d) : Machine d where
  Label := Option (P.Label ⊕ Q.Label)
  entry := none
  code
    | none => .test i r f (some (some (.inl P.entry))) (some (some (.inr Q.entry)))
    | some (.inl p) => (P.code p).map (link (some ∘ Sum.inl) none)
    | some (.inr q) => (Q.code q).map (link (some ∘ Sum.inr) none)

def loop (i : Fin d) (r : Reg) (f : Flag) (P : Machine d) : Machine d where
  Label := Option P.Label
  entry := none
  code
    | none => .test i r f (some (some P.entry)) none
    | some p => (P.code p).map (link some (some none))

variable {i : Fin d} {r : Reg} {f : Flag} {P Q : Machine d} {v w u : Memory d} {m n : ℕ}

theorem atom (a : Op) : (single i r a).Done v (v.edit i r a) 1 :=
  Path.step rfl .refl

theorem chain (h : P.Done v w n) (k : Q.Done w u m) : (P.seq Q).Done v u (n+m) := by
  have hp := Path.map (N:=P.seq Q) (M:=P) Sum.inl (some (.inr Q.entry)) (fun _ => rfl) h
  have hq := Path.map (N:=P.seq Q) (M:=Q) Sum.inr none (fun _ => rfl) k
  exact hp.trans hq

theorem yes (e : v.bit i r f = true) (h : P.Done v w n) :
    (test i r f P Q).Done v w (n+1) := by
  have hp := Path.map (N:=test i r f P Q) (M:=P) (some ∘ Sum.inl) none (fun _ => rfl) h
  refine Path.step ?_ hp
  simp [next,test,Inst.run,e,link]

theorem no (e : v.bit i r f = false) (h : Q.Done v w n) :
    (test i r f P Q).Done v w (n+1) := by
  have hp := Path.map (N:=test i r f P Q) (M:=Q) (some ∘ Sum.inr) none (fun _ => rfl) h
  refine Path.step ?_ hp
  simp [next,test,Inst.run,e,link]

theorem exitLoop (e : v.bit i r f = false) : (loop i r f P).Done v v 1 := by
  refine Path.step ?_ .refl
  simp [next,loop,Inst.run,e]

theorem enterLoop (e : v.bit i r f = true) (h : P.Done v w n)
    (k : (loop i r f P).Done w u m) : (loop i r f P).Done v u (n+m+1) := by
  have hp := Path.map (N:=loop i r f P) (M:=P) some (some none) (fun _ => rfl) h
  refine Path.step ?_ (hp.trans k)
  simp [next,loop,Inst.run,e,link]

end Machine
end HardRank.Stack

#print axioms HardRank.Stack.Machine.enterLoop
#print axioms HardRank.Stack.Machine.chain
