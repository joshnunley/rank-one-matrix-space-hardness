import URepeat

namespace HardRank.Stack

def translate : Prog → Code
  | .arg => idle
  | .lit k => literal k
  | .first => left
  | .second => right
  | .shape => shape
  | .inc => next
  | .dec => prev
  | .both a b => both (translate a) (translate b)
  | .seq a b => .seq (translate a) (translate b)
  | .branch c a b => branch (translate c) (translate a) (translate b)
  | .loop c a b => loopCode (translate c) (translate a) (translate b)

theorem good (p : Prog) : Good p (translate p) := by
  induction p with
  | arg => exact fun x => ⟨_,idles (clean x.bits),by simp only [Prog.run,Prog.emit]; omega⟩
  | lit k => exact fun x => ⟨_,emitted x k,by simp only [Prog.run,Prog.emit,V.weight_num]; omega⟩
  | first => exact fun x => ⟨_,left_ok x,by simp only [Prog.run,Prog.emit]; omega⟩
  | second => exact fun x => ⟨_,right_ok x,by simp only [Prog.run,Prog.emit]; omega⟩
  | shape => exact fun x => ⟨_,shape_ok x,by simp only [Prog.run,Prog.emit]; omega⟩
  | inc => exact fun x => ⟨_,next_ok x,by simp only [Prog.run,Prog.emit]; omega⟩
  | dec => exact fun x => ⟨_,prev_ok x,by simp only [Prog.run,Prog.emit]; omega⟩
  | both a b ha hb => exact good_both ha hb
  | seq a b ha hb => exact good_seq ha hb
  | branch c a b hc ha hb => exact good_branch hc ha hb
  | loop c a b hc ha hb => exact good_loop hc ha hb

theorem translated (p : Prog) (x : V) :
    Runs (translate p) (clean x.bits) (clean (p.run x).1.bits) (100*(p.run x).2) := by
  obtain ⟨n,h,e⟩ := good p x
  exact h.le (by omega)

end HardRank.Stack

#print axioms HardRank.Stack.translated
