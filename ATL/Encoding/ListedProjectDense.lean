import ATL.Encoding.ListedProjectCutCall

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

open RowMachine (Deck)

theorem write (s : Deck Word) (m x a o : Word) :
    run (x.length+1) (.write,stage {s with result := o} m [] a x) =
      (.flip,stage {s with result := push x o} m [] (push x a) []) := by
  induction x generalizing a o with
  | nil => rfl
  | cons b x ih =>
    rw [show b::x = [b]++x from rfl,push_append,push_append]
    apply more
    exact ih (b::a) (b::o)

theorem flip (s : Deck Word) (m a x : Word) :
    run (a.length+1) (.flip,stage s m [] a x) =
      (.pipe (.generate .flip),stage s m [] [] (push a x)) := by
  induction a generalizing x with
  | nil => rfl
  | cons b a ih =>
    rw [show b::a = [b]++a from rfl,push_append]
    apply more
    exact ih (b::x)

theorem inverse (x : Word) : push (push x []) [] = x := by simp [push]

theorem length (x : Word) : (push x []).length = x.length := by simp [push]

def denseTime (r : Row k p q) :=
  let n := (MenuControl.input r.menus).length
  (Batch.menus r).length+1+(n+1)+(n+1)+(n+1)

def beginPipe (r : Row k p q) :=
  Pipe.gen (Batch.menus r) [] (marks (indexWidth q)) (Layer.boot (MenuControl.input r.menus))

theorem dense (r : Row k p q) (w o : Word) (n : Nat) :
    run (denseTime r) (.menus,pair r w o n) =
      inside .pipe (work w (push (MenuControl.input r.menus) o) k p n 0) (beginPipe r) := by
  let m := Batch.menus r
  let x := MenuControl.input r.menus
  let s := work w o k p n (indexWidth q)
  have a := menus s (push m []) [] (push x [])
  have b := arities s m (push x []) []
  have c := write s m x [] o
  have d := flip {s with result := push x o} m (push x []) []
  rw [length,inverse] at a b d
  exact join (join (join a b) c) d

def pipeTime (r : Row k p q) := Layer.time r.menus+1+Batch.duration r+1

theorem generate (r : Row k p q) :
    Local.run Pipe.prog (pipeTime r) (beginPipe r) = Pipe.finish r [] [] ∧
    ∀ n, Pipe.prog.final (Local.run Pipe.prog n (beginPipe r)).pc = true ↔ pipeTime r ≤ n := by
  let m := Batch.menus r
  let g := Pipe.gen m [] (marks (indexWidth q))
  have b := Forward.Local.segment Layer.prog Pipe.prog g (Pipe.genStep m [] (marks (indexWidth q)))
    ⟨Layer.generated r.menus,Layer.first r.menus⟩
  have c := Forward.Local.segment Batch.prog Pipe.prog Pipe.batch Pipe.batchStep (Batch.first r [] [])
  have u : Local.step Pipe.prog (g (Layer.done (ActionBits.store r.menus))) =
      Pipe.batch (Batch.start r [] []) := by
    simp only [Batch.start,List.append_nil]
    rfl
  have z : Local.run Pipe.prog (Layer.time r.menus+1+Batch.duration r)
      (beginPipe r) = Pipe.batch (Batch.finish r [] []) := by
    rw [Forward.Local.add Pipe.prog (_+1),Forward.Local.add Pipe.prog (Layer.time _)]
    unfold beginPipe
    rw [b]
    change Local.run Pipe.prog (Batch.duration r) (Local.step Pipe.prog (g (Layer.done _))) = _
    rw [u,c]
  exact Forward.Local.halt Pipe.prog z rfl rfl rfl

end ATL.Encoding.Listed.Wire.Pull.Project.Model
