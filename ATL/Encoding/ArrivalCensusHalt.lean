import ATL.Encoding.ArrivalLocalHalt

/-! Exact completion, including the query left under the restored rows.
No capacity is supplied on entry. -/
namespace ATL.Encoding.Listed.Forward.Census
open Slices Tags MenuControl
variable {k p : Nat}

def price (d : Nat) (rs : List (Part k p)) :=
  elapsed d rs + (((rs.flatMap Feed.raw).length+1 + rs.length) + 1) + 1

theorem before (rs : List (Part k p)) (i : Word) (d : Nat) (h : Feed.Fits d rs) :
    let a := rs.flatMap Feed.raw ++ i
    Local.run prog (price d rs - 1) (boot a p k rs.length d) =
      endAt a p k rs.length d (rs.length+volume rs) := by
  dsimp only
  rw [price,Nat.add_sub_cancel,boot,Local.add,batch _ _ _ _ _ _ h,Nat.zero_add,Local.run]
  let s := push (rs.flatMap Feed.raw) []
  change Local.run prog _ (st .rewind i s 0 rs.length p k d 0 0 0 0 (rs.length+volume rs)) = _
  have g := rewind i s rs.length p k d (rs.length+volume rs)
  rw [show s.length = (rs.flatMap Feed.raw).length by simp [s,push]] at g
  rw [Local.add,g,rows,Nat.zero_add]
  simp [s,push]

def suffix (x : GameInput) :=
  (encodeGame x).drop (Feed.headerSize x.players.val x.atoms.val x.states.val)

def start (x : GameInput) :=
  boot (suffix x) x.atoms.val x.players.val x.states.val (indexWidth x.states.val)

def done (i : Word) (p k q d v : Nat) := st .done i [] q 0 p k d 0 0 0 0 v

def target (x : GameInput) :=
  done (suffix x) x.atoms.val x.players.val x.states.val (indexWidth x.states.val)
    (capacity (view x)).val

def time (x : GameInput) := price (indexWidth x.states.val) (parts x)

theorem execution (x : GameInput) :
    Local.run prog (time x) (start x) = target x ∧
    ∀ n, prog.final (Local.run prog n (start x)).pc = true ↔ time x ≤ n := by
  have g := before (parts x) (putTree x.formula []) _ (Feed.fits x)
  dsimp only at g
  rw [← Feed.suffix,show (parts x).length = x.states.val by simp [parts]] at g
  exact Local.halt prog g rfl rfl rfl

theorem physical (x : GameInput) :
    Local.after prog (2*time x) (Local.install (start x)) = Local.install (target x) ∧
    ∀ n, Local.stopped prog (Local.after prog n (Local.install (start x))).phase = true ↔
      2*time x ≤ n := Local.physical prog (execution x)

end ATL.Encoding.Listed.Forward.Census
