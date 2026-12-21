import ATL.Encoding.ListedProjectMember

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

open Arithmetic (predDigits)

theorem reset (s : Data) (i j : Nat) (g : Flags) (b : Bool) :
    drive (j+1) (st (.reset b) g {s with player := marks i,usedPlayer := marks j}) =
      st (.emit b) g {s with player := marks (i+j),usedPlayer := []} := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i+j.succ = i.succ+j by omega]
    apply more
    exact ih (i+1)

def write (u o : Word) (b : Bool) := if b then push u o else o

theorem emit (s : Data) (u l o : Word) (g : Flags) (b : Bool) :
    drive (u.length+1) (st (.emit b) g {s with right := u,spent := l,out := o}) =
      st (.sub true) (hit g b) {s with right := [],spent := push u l,out := write u o b} := by
  induction u generalizing l o with
  | nil => cases b <;> rfl
  | cons a u ih =>
    rw [show a::u = [a]++u from rfl,write,push_append,push_append]
    apply more
    cases b
    · exact ih (a::l) o
    · exact ih (a::l) (a::o)

theorem sub (s : Data) (u l : Word) (g : Flags) (b : Bool) :
    let r := if b then predDigits u else (u,false,0)
    drive (u.length+1) (st (.sub b) g {s with right := l,spent := u}) =
      st (.rewind r.2.1) g {s with right := push r.1 l,spent := []} := by
  dsimp only
  induction u generalizing b l with
  | nil => cases b <;> rfl
  | cons a u ih =>
    apply more
    cases b <;> cases a <;> simp only [if_true,Bool.false_eq_true,if_false,predDigits,
      push,List.reverse_cons,List.append_assoc,List.singleton_append]
    · exact ih (false::l) false
    · exact ih (true::l) false
    · exact ih (true::l) true
    · exact ih (false::l) false

theorem rewind (s : Data) (a w : Word) (g : Flags) (last : Bool) :
    drive (a.length+1) (st (.rewind last) g {s with left := a,menu := w}) =
      st (if last then .start else .player true) (if last then close g else g)
        {s with left := [],menu := if last then w else push a w} := by
  induction a generalizing w with
  | nil => cases last <;> rfl
  | cons b a ih =>
    rw [show b::a = [b]++a from rfl,push_append]
    apply more
    cases last
    · exact ih (b::w)
    · exact ih w

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
