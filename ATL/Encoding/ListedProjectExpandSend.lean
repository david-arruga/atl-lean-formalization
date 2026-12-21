import ATL.Encoding.ListedProjectExpandCut

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

def buffer (a : Feed.Aux Word) (s : RowMachine.Deck Word) (l h x v : Word) : Deck Word :=
  ⟨{a with product := v},{s with core := {s.core with left := l,right := h},result := x}⟩

theorem menus (a : Feed.Aux Word) (s : RowMachine.Deck Word) (f : Bool) (l h x v : Word) :
    run (l.length+1) (.menus f,buffer a s l h x v) =
      (.labelBits f,buffer a s [] h x (push l v)) := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih =>
    rw [show b::l = [b]++l from rfl,push_append]
    apply more
    exact ih (b::v)

theorem labelBits (a : Feed.Aux Word) (s : RowMachine.Deck Word) (f : Bool) (h x v : Word) :
    run (x.length+1) (.labelBits f,buffer a s [] h x v) =
      (.clear f,buffer a s [] h [] (push x v)) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [show b::x = [b]++x from rfl,push_append]
    apply more
    exact ih (b::v)

theorem clear (a : Feed.Aux Word) (s : RowMachine.Deck Word) (f : Bool) (h v : Word) :
    run (h.length+1) (.clear f,buffer a s [] h [] v) =
      (.send f,buffer a s [] [] [] v) := by
  induction h with
  | nil => rfl
  | cons b h ih => exact ih

def inbox (a : Feed.Aux Word) (v r o : Word) : Feed.Aux Word :=
  {a with product := v,rows := r,input := o}

theorem send (a : Feed.Aux Word) (s : RowMachine.Deck Word) (f : Bool) (v r o : Word) :
    run (v.length+1) (.send f,⟨inbox a v r o,s⟩) =
      (if f then .erase else .borrow true,
        ⟨inbox a [] (push v r) (Resolve.write v o f),s⟩) := by
  induction v generalizing r o with
  | nil => cases f <;> rfl
  | cons b v ih =>
    rw [show b::v = [b]++v from rfl,Resolve.write,push_append,push_append]
    apply more
    cases f
    · exact ih (b::r) o
    · exact ih (b::r) (b::o)

theorem erase (s : Deck Word) (v : Word) :
    run (v.length+1) (.erase,pair s v []) = (.rewind,pair s [] []) := by
  induction v with
  | nil => rfl
  | cons b v ih => exact ih

def returnTo (s : Deck Word) (r w : Word) : Deck Word :=
  ⟨{s.aux with rows := r},{s.data with field := w}⟩

theorem rewind (s : Deck Word) (r w : Word) :
    run (r.length+1) (.rewind,returnTo s r w) =
      (.next,returnTo s [] (push r w)) := by
  induction r generalizing w with
  | nil => rfl
  | cons b r ih =>
    rw [show b::r = [b]++r from rfl,push_append]
    apply more
    exact ih (b::w)

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
