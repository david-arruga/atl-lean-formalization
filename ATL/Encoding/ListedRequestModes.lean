import ATL.Encoding.ListedRequestRow

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

inductive Mode where
  | direct
  | buffered
  deriving Repr, DecidableEq

structure Record where
  output : Output
  external : Log
  internal : Log

variable {k p q : Nat}

def drive (mode : Mode) (first : Fin k) (read : Read k p q) : Record :=
  match mode with
  | .direct =>
    let t := runRow first read
    ⟨t.1,t.2,[]⟩
  | .buffered =>
    let cells := Vector.ofFn read
    let staged := (List.finRange k).flatMap fun a => cells[a.val].2
    let t := runRow first (fun a => cells[a.val])
    ⟨t.1,staged,t.2⟩

def sweep (k i : Nat) : Log := (List.finRange k).map fun a => (i,a.val)

def directLog (k i n : Nat) : Log := (i,0) :: repeatLog (sweep k i) (n+1)

def outer (mode : Mode) (k i n : Nat) : Log :=
  match mode with
  | .direct => directLog k i n
  | .buffered => sweep k i

def inner (mode : Mode) (k i n : Nat) : Log :=
  match mode with
  | .direct => []
  | .buffered => directLog k i n

theorem drive_eq (mode : Mode) (r : Row k p q) (hk : 0 < k) (i : Nat) :
    drive mode ⟨0,hk⟩ (model r (fun a => [(i,a.val)])) =
      ⟨r.prepared,outer mode k i (entries r.menus),inner mode k i (entries r.menus)⟩ := by
  have one : ((List.finRange k).flatMap fun a => [(i,a.val)]) = sweep k i := by
    unfold sweep
    generalize List.finRange k = xs
    induction xs <;> simp [*]
  cases mode <;> simp only [drive,Vector.getElem_ofFn,Fin.eta,run_eq,one,outer,inner,directLog]
  · rfl
  · simp [model,sweep] at one ⊢
    exact one

def channel (x : Frame) :=
  let m := Directory.layout (Directory.labels x) (Directory.menus x)
  fun (s : Fin x.states.val) (a : Fin x.players.val) =>
    let z := Directory.access m s.val a.val
    (z.1.get (by simp [z,m,Directory.access_ok]),[(s.val,a.val)])

theorem channel_eq (x : Frame) (s : Fin x.states.val) :
    channel x s = model (x.rows s) (fun a => [(s.val,a.val)]) := by
  funext a
  simp [channel,Directory.access_ok,Directory.labels,Directory.menus,model]

def rows (mode : Mode) (x : Frame) :=
  let get := channel x
  (List.finRange x.states.val).map fun s => drive mode ⟨0,x.players.property⟩ (get s)

theorem rows_eq (mode : Mode) (x : Frame) :
    rows mode x = (List.finRange x.states.val).map fun s =>
      let n := entries (x.rows s).menus
      Record.mk (x.rows s).prepared (outer mode x.players.val s.val n)
        (inner mode x.players.val s.val n) := by
  simp only [rows,channel_eq,drive_eq]

theorem outputs (mode : Mode) (x : Frame) : (rows mode x).map Record.output = batch x := by
  simp [rows_eq,batch,Function.comp_def]

end ATL.Encoding.Listed.Wire.Pull.Schedule
