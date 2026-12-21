import ATL.Encoding.ListedProjectDense

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

open RowMachine (Deck)

def lanes (s : Deck Word) (x y : Word) : Deck Word :=
  {s with core := {s.core with menu := x,out := y}}

theorem erase (s : Deck Word) (x y : Word) :
    run (x.length+1) (.erase,lanes s x y) = (.reverse,lanes s [] y) := by
  induction x with
  | nil => rfl
  | cons _ _ ih => apply more; exact ih

theorem reverse (s : Deck Word) (x y : Word) :
    run (y.length+1) (.reverse,lanes s x y) =
      (.resolve (.start,⟨true,.zero⟩),lanes s (push y x) []) := by
  induction y generalizing x with
  | nil => rfl
  | cons b y ih =>
    rw [show b::y = [b]++y from rfl,push_append]
    apply more
    exact ih (b::x)

def transferTime (r : Row k p q) :=
  pipeTime r + 1 + ((Batch.menus r).length+1) + ((Batch.table r).length+1)

theorem transfer (r : Row k p q) (w o : Word) (n : Nat) :
    run (transferTime r) (inside .pipe (work w o k p n 0) (beginPipe r)) =
      wired resolveWire .resolve (work w [] 0 p n 0) (Resolve.boot k q (Batch.table r) o true) := by
  let s := work w o k p n (indexWidth q)
  have h := segment Pipe.prog _ (pipeStep (work w o k p n 0)) (generate r)
  have a := erase s (Batch.menus r) (push (Batch.table r) [])
  have b := reverse s [] (push (Batch.table r) [])
  rw [length,inverse] at b
  have t : run 1 (inside .pipe (work w o k p n 0) (Pipe.finish r [] [])) =
      (.erase,lanes s (Batch.menus r) (push (Batch.table r) [])) := by
    simp only [Pipe.finish,Batch.finish,List.append_nil]
    rfl
  exact join (join (join h t) a) b

theorem resolve (r : Row k p q) (hk : 0 < k) (ok : r.Valid) (w o : Word) (n : Nat) :
    run (Resolve.time r+1)
      (wired resolveWire .resolve (work w [] 0 p n 0) (Resolve.boot k q (Batch.table r) o true)) =
      (.loop,work w (push (r.emit (fullProfiles r.menus)).bits o) k p n (indexWidth q)) := by
  have h := segment Resolve.prog _ (resolveStep (work w [] 0 p n 0)) (Resolve.first r hk o)
  rw [add _ (Resolve.time r),h,Resolve.finish,(r.run_ok).mpr ok,Resolve.correct r hk ok]
  rfl

end ATL.Encoding.Listed.Wire.Pull.Project.Model
