import ATL.Encoding.RelationSeed

namespace ATL.Encoding.Listed.Relation.VM.Seed
open Forward Stack

theorem restore (b : Bool) (f : Frame) (p : Nat) (x y o : Word) (n : Nat) :
    Local.run prog (n+1) (st (.restore b) f p x y o n) =
      st (if b then .col else .row) f (p+n) x y o := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [show p+n.succ = p+1+n by omega]
    exact ih (p+1)

theorem right (f : Frame) (x y o v : Word) (n : Nat) :
    Local.run prog (v.length+1) (st (.advance true) f v.length x (v++y) o n) =
      st (.restore true) {f with h := v.reverse ++ f.h} 0 x y o (n+v.length) := by
  induction v generalizing f n with
  | nil => rfl
  | cons a v ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,show n+(v.length+1) = n+1+v.length by omega]
    exact ih {f with h := a::f.h} (n+1)

theorem left (f : Frame) (x y o v : Word) (n : Nat) :
    Local.run prog (v.length+1) (st (.advance false) f v.length (v++x) y o n) =
      st (.restore false) {f with l := v.reverse ++ f.l} 0 x y o (n+v.length) := by
  induction v generalizing f n with
  | nil => rfl
  | cons a v ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,show n+(v.length+1) = n+1+v.length by omega]
    exact ih {f with l := a::f.l} (n+1)

def slide (p : Nat) := (p+1)+(p+1)

theorem columnStep (f : Frame) (x y o v : Word) :
    Local.run prog (slide v.length) (st (.advance true) f v.length x (v++y) o) =
      st .col {f with h := v.reverse ++ f.h} v.length x y o := by
  rw [slide,Local.add,right,Nat.zero_add,restore,Nat.zero_add]
  rfl

theorem rowStep (f : Frame) (x y o v : Word) :
    Local.run prog (slide v.length) (st (.advance false) f v.length (v++x) y o) =
      st .row {f with l := v.reverse ++ f.l} v.length x y o := by
  rw [slide,Local.add,left,Nat.zero_add,restore,Nat.zero_add]
  rfl

theorem rewindY (f : Frame) (p : Nat) (x y o h : Word) :
    Local.run prog (h.length+1) (st (.rewind true) {f with h := h} p x y o) =
      st (.count true) {f with h := []} p x (h.reverse ++ y) o := by
  induction h generalizing y with
  | nil => rfl
  | cons a h ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact ih (a::y)

theorem rewindX (f : Frame) (p : Nat) (x y o l : Word) :
    Local.run prog (l.length+1) (st (.rewind false) {f with l := l} p x y o) =
      st (.count false) {f with l := []} p (l.reverse ++ x) y o := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact ih (a::x)

theorem countY (f : Frame) (p : Nat) (x y o : Word) (r j : Nat) :
    Local.run prog (j+1) (st (.count true) {f with r := r,j := j} p x y o) =
      st (.advance false) {f with r := r+j,j := 0} p x y o := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [show r+j.succ = r+1+j by omega]
    exact ih (r+1)

theorem countX (f : Frame) (p : Nat) (x y o : Word) (q i : Nat) :
    Local.run prog (i+1) (st (.count false) {f with q := q,i := i} p x y o) =
      st (.barrier 0) {f with q := q+i,i := 0} p x y o := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih =>
    rw [show q+i.succ = q+1+i by omega]
    exact ih (q+1)

end ATL.Encoding.Listed.Relation.VM.Seed
