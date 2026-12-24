import ATL.Encoding.ArrivalCommonRadixCaptureRow

/-! The reference stack survives the rewind. The clock stays equal
to Census.time because both writes use the same pair of pulses. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Capture
open MenuControl Slices Tags
open Census (elapsed rowTime)
variable {k p : Nat}
theorem batch (d : Nat) (rs : List (Part k p)) (o i s : Word) (r v : Nat) (h : Feed.Fits d rs) :
    Local.run prog (elapsed d rs) (boundary o (rs.flatMap Feed.raw ++ i) s rs.length r p k d v) =
      boundary (push (rs.flatMap Part.dest) o) i (push (rs.flatMap Feed.raw) s) 0 (r+rs.length) p k d (v+rs.length+volume rs) := by
  induction rs generalizing o r s v with
  | nil => simp [push,Tags.volume,Census.elapsed]; rfl
  | cons y ys ih =>
    rw [show elapsed d (y::ys) = rowTime d y + elapsed d ys from rfl,
      List.flatMap_cons,List.append_assoc,List.length_cons,Local.add,
      row _ _ _ _ _ _ _ _ _ _ (h y (by simp)),
      ih _ _ _ _ (fun z hz => h z (List.mem_cons_of_mem _ hz)),push_append,List.flatMap_cons,push_append]
    rw [show volume (y::ys) = entries y.menus + volume ys from rfl,
      show r+1+ys.length = r+(ys.length+1) by omega]
    congr 1
    omega

theorem rewind (o i s : Word) (r p k d v : Nat) :
    Local.run prog (s.length+1) (st o .rewind i s 0 r p k d 0 0 0 0 v) =
      st o .rows (push s i) [] 0 r p k d 0 0 0 0 v := by
  induction s generalizing i with
  | nil => rfl
  | cons x s ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (s.length+1) (st o .rewind (x::i) s 0 r p k d 0 0 0 0 v) = _
    rw [ih]
    simp [push,List.append_assoc]

def endAt (o i : Word) (p k q d v : Nat) := st o .rows i [] q 0 p k d 0 0 0 0 v

theorem rows (o i : Word) (n r p k d v : Nat) :
    Local.run prog r (st o .rows i [] n r p k d 0 0 0 0 v) =
      endAt o i p k (n+r) d v := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [show n+r.succ = n+1+r by omega]
    exact ih (n+1)

theorem before (rs : List (Part k p)) (i : Word) (d : Nat) (h : Feed.Fits d rs) :
    let a := rs.flatMap Feed.raw ++ i
    Local.run prog (Census.price d rs - 1) (boundary [] a [] rs.length 0 p k d 0) =
      endAt (push (rs.flatMap Part.dest) []) a p k rs.length d (rs.length+volume rs) := by
  dsimp only
  rw [Census.price,Nat.add_sub_cancel,Local.add,batch _ _ _ _ _ _ _ h,Nat.zero_add,Local.run]
  let s := push (rs.flatMap Feed.raw) []
  change Local.run prog _ (st (push (rs.flatMap Part.dest) []) .rewind i s 0 rs.length p k d 0 0 0 0 (rs.length+volume rs)) = _
  have g := rewind (push (rs.flatMap Part.dest) []) i s rs.length p k d (rs.length+volume rs)
  rw [show s.length = (rs.flatMap Feed.raw).length by simp [s,push]] at g
  rw [Local.add,g,rows,Nat.zero_add]
  simp [s,push]


variable (x : GameInput) (u : Word)

def start := boundary [] (Bare.rows x ++ u) [] x.states.val 0 x.atoms.val x.players.val
  (indexWidth x.states.val) 0

def result := st (push (Front.targets x) []) .done (Bare.rows x ++ u) [] x.states.val 0
  x.atoms.val x.players.val (indexWidth x.states.val) 0 0 0 0 (Prime.total x)

theorem complete :
    Local.run prog (Census.time x) (start x u) = result x u ∧
    ∀ j, prog.final (Local.run prog j (start x u)).pc = true ↔ Census.time x ≤ j := by
  have g := before (parts x) u _ (Feed.fits x)
  dsimp only at g
  rw [show (parts x).length = x.states.val by simp [parts]] at g
  exact Local.halt prog g rfl rfl rfl

theorem physical :
    let a := Local.install (start x u)
    let t := 2*Census.time x
    Local.after prog t a = Local.install (result x u) ∧
    ∀ j, Local.stopped prog (Local.after prog j a).phase = true ↔ t ≤ j :=
  Local.physical prog (complete x u)

end ATL.Encoding.Listed.Forward.Common.Restricted.Capture
