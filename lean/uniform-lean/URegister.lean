import UMove
namespace HardRank.Stack

variable {a b c d e : Word}

theorem clearA : Runs (clear .a) ⟨a,b,c,d,e⟩ ⟨[],b,c,d,e⟩ (2*a.length+1) :=
  clear_all .a (fun x => ⟨x,b,c,d,e⟩) (fun _ => rfl) (fun _ _ => rfl) _

theorem clearB : Runs (clear .b) ⟨a,b,c,d,e⟩ ⟨a,[],c,d,e⟩ (2*b.length+1) :=
  clear_all .b (fun x => ⟨a,x,c,d,e⟩) (fun _ => rfl) (fun _ _ => rfl) _

theorem clearC : Runs (clear .c) ⟨a,b,c,d,e⟩ ⟨a,b,[],d,e⟩ (2*c.length+1) :=
  clear_all .c (fun x => ⟨a,b,x,d,e⟩) (fun _ => rfl) (fun _ _ => rfl) _

theorem clearD : Runs (clear .d) ⟨a,b,c,d,e⟩ ⟨a,b,c,[],e⟩ (2*d.length+1) :=
  clear_all .d (fun x => ⟨a,b,c,x,e⟩) (fun _ => rfl) (fun _ _ => rfl) _

theorem clearE : Runs (clear .e) ⟨a,b,c,d,e⟩ ⟨a,b,c,d,[]⟩ (2*e.length+1) :=
  clear_all .e (fun x => ⟨a,b,c,d,x⟩) (fun _ => rfl) (fun _ _ => rfl) _

theorem moveAC : Runs (move .a .c) ⟨a,b,c,d,e⟩
    ⟨[],b,a.reverse ++ c,d,e⟩ (4*a.length+1) :=
  move_all .a .c (fun x y => ⟨x,b,y,d,e⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) _ _

theorem moveCA : Runs (move .c .a) ⟨a,b,c,d,e⟩
    ⟨c.reverse ++ a,b,[],d,e⟩ (4*c.length+1) :=
  move_all .c .a (fun x y => ⟨y,b,x,d,e⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) _ _

theorem moveAD : Runs (move .a .d) ⟨a,b,c,d,e⟩
    ⟨[],b,c,a.reverse ++ d,e⟩ (4*a.length+1) :=
  move_all .a .d (fun x y => ⟨x,b,c,y,e⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) _ _

theorem moveDA : Runs (move .d .a) ⟨a,b,c,d,e⟩
    ⟨d.reverse ++ a,b,c,[],e⟩ (4*d.length+1) :=
  move_all .d .a (fun x y => ⟨y,b,c,x,e⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) _ _

theorem moveBC : Runs (move .b .c) ⟨a,b,c,d,e⟩
    ⟨a,[],b.reverse ++ c,d,e⟩ (4*b.length+1) :=
  move_all .b .c (fun x y => ⟨a,x,y,d,e⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) _ _

theorem moveDC : Runs (move .d .c) ⟨a,b,c,d,e⟩
    ⟨a,b,d.reverse ++ c,[],e⟩ (4*d.length+1) :=
  move_all .d .c (fun x y => ⟨a,b,y,x,e⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) _ _

theorem moveEA : Runs (move .e .a) ⟨a,b,c,d,e⟩
    ⟨e.reverse ++ a,b,c,d,[]⟩ (4*e.length+1) :=
  move_all .e .a (fun x y => ⟨y,b,c,d,x⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) _ _

theorem spreadCAB : Runs (spread .c .a .b) ⟨a,b,c,d,e⟩
    ⟨c.reverse ++ a,c.reverse ++ b,[],d,e⟩ (5*c.length+1) :=
  spread_all .c .a .b (fun x y z => ⟨y,z,x,d,e⟩) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) _ _ _

theorem spreadCAD : Runs (spread .c .a .d) ⟨a,b,c,d,e⟩
    ⟨c.reverse ++ a,b,[],c.reverse ++ d,e⟩ (5*c.length+1) :=
  spread_all .c .a .d (fun x y z => ⟨y,b,x,z,e⟩) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) _ _ _

def dup := move .a .c ;;ₛ spread .c .a .b
def readB := move .b .c ;;ₛ spread .c .a .b
def readD := move .d .c ;;ₛ spread .c .a .d
def restore := move .b .c ;;ₛ move .c .a

theorem duplicate : Runs dup (clean a) ⟨a,a,[],[],[]⟩ (9*a.length+2) := by
  have h := (moveAC (a:=a) (b:=[]) (c:=[]) (d:=[]) (e:=[])).seq spreadCAB
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  exact h.le (by omega)

theorem loadB : Runs readB ⟨a,b,[],d,e⟩ ⟨b ++ a,b,[],d,e⟩ (9*b.length+2) := by
  have h := (moveBC (a:=a) (b:=b) (c:=[]) (d:=d) (e:=e)).seq spreadCAB
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  exact h.le (by omega)

theorem loadD : Runs readD ⟨a,b,[],d,e⟩ ⟨d ++ a,b,[],d,e⟩ (9*d.length+2) := by
  have h := (moveDC (a:=a) (b:=b) (c:=[]) (d:=d) (e:=e)).seq spreadCAD
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  exact h.le (by omega)

theorem restored : Runs restore ⟨[],b,[],d,e⟩ ⟨b,[],[],d,e⟩ (8*b.length+2) := by
  have h := (moveBC (a:=[]) (b:=b) (c:=[]) (d:=d) (e:=e)).seq moveCA
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  exact h.le (by omega)

end HardRank.Stack

#print axioms HardRank.Stack.duplicate
#print axioms HardRank.Stack.loadB
