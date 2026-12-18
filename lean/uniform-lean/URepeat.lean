import UControl

namespace HardRank.Stack

open Prog

def pack :=
  push .a false ;;ₛ readD ;;ₛ push .a false ;;ₛ readB ;;ₛ push .a true ;;ₛ push .a true

theorem packed (x y : V) (i : ℕ) (e : Word) :
    Runs pack ⟨y.bits,x.bits,[],unary i,e⟩ ⟨(frame x i y).bits,x.bits,[],unary i,e⟩
      (9*i+9*x.weight+8) := by
  have h := loadD (a:=false::y.bits) (b:=x.bits) (d:=unary i) (e:=e)
  have h' := loadB (a:=false::(unary i ++ false::y.bits)) (b:=x.bits) (d:=unary i) (e:=e)
  have ht := h'.seq ((Runs.edit .a (.push true)).seq (Runs.edit .a (.push true)))
  have hh := (Runs.edit (s:=⟨y.bits,x.bits,[],unary i,e⟩) .a (.push false)).seq
    (h.seq ((Runs.edit .a (.push false)).seq ht))
  simp only [frame,V.bits,List.cons_append,List.append_assoc,unary] at hh ⊢
  exact hh.le (by simp; omega)

def iter (body : Code) :=
  pop .e ;;ₛ pack ;;ₛ push .d true ;;ₛ body.call

def loopCode (c seed body : Code) :=
  dup ;;ₛ c.call ;;ₛ count ;;ₛ readB ;;ₛ seed.call ;;ₛ
    Code.loop .e .full (iter body) ;;ₛ clear .b ;;ₛ clear .d

variable {p q c : Prog} {P Q C : Code}

theorem iterated (hq : Good q Q) (x y : V) (k : ℕ) (e : Word) :
    Segment .e .full (iter Q)
      ⟨y.bits,x.bits,[],[],unary k ++ e⟩
      ⟨(steps q.run x y k).1.bits,x.bits,[],unary k,e⟩
      (100*(steps q.run x y k).2) := by
  induction k generalizing e with
  | zero => exact Segment.refl.le (Nat.zero_le _)
  | succ i ih =>
    let z := (steps q.run x y i).1
    obtain ⟨n,hn,en⟩ := hq (frame x i z)
    have hp := packed x z i e
    have he := Runs.edit (s:=⟨z.bits,x.bits,[],unary i,true::e⟩) .e .pop
    have hd := Runs.edit (s:=⟨(frame x i z).bits,x.bits,[],unary i,e⟩) .d (.push true)
    have hs : Runs (iter Q) ⟨z.bits,x.bits,[],unary i,true::e⟩
        ⟨(q.run (frame x i z)).1.bits,x.bits,[],unary (i+1),e⟩
        (1+((9*i+9*x.weight+8)+(1+n))) := he.seq (hp.seq (hd.seq (Runs.call hn)))
    rw [show unary (i+1) ++ e = unary i ++ true::e from by simp [unary,List.replicate_succ']]
    apply ((ih (true::e)).trans (Segment.once (r:=.e) (f:=.full) rfl hs)).le
    rw [steps]
    dsimp only [z,frame] at en ⊢
    simp only [V.weight_pair,V.weight_num] at en ⊢
    omega

theorem good_loop (hc : Good c C) (hp : Good p P) (hq : Good q Q) :
    Good (.loop c p q) (loopCode C P Q) := by
  intro x
  obtain ⟨k,hk,ek⟩ := hc x
  obtain ⟨n,hn,en⟩ := hp x
  let m := (c.run x).1.value
  have ho : m ≤ (c.run x).1.weight := V.value_le _
  have hs := (iterated hq x (p.run x).1 m []).close rfl
  have ht := loadB (a:=[]) (b:=x.bits) (d:=[]) (e:=unary m)
  rw [List.append_nil] at hs ht
  have hc' := clearB (a:=(steps q.run x (p.run x).1 m).1.bits) (b:=x.bits) (c:=[]) (d:=unary m) (e:=[])
  have hf := hs.seq (hc'.seq clearD)
  have hy := (count_ok (c.run x).1 x.bits).seq (ht.seq ((Runs.call hn).seq hf))
  refine ⟨_,(duplicate (a:=x.bits)).seq ((Runs.call hk).seq hy),?_⟩
  simp only [Prog.run,m,V.length_bits,unary_len]
  unfold m at ho
  omega

end HardRank.Stack

#print axioms HardRank.Stack.good_loop
