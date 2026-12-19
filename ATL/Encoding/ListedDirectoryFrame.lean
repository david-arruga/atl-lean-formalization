import ATL.Encoding.ListedDirectoryAccess

namespace ATL.Encoding.Listed.Wire.Pull.Directory

open Header Local GameCost

variable {q k : Nat} {α β : Type}

def get (g : Fin q → α) (f : Fin q → Fin k → β) :=
  let m := layout g f
  fun (i : Fin q) (j : Fin k) =>
    (access m i.val j.val).1.get (by simp [m,access_ok])

theorem get_eq (g : Fin q → α) (f : Fin q → Fin k → β) (i : Fin q) (j : Fin k) :
    get g f i j = (g i,f i j) := by
  simp [get,access_ok]

def labels (x : Frame) (i : Fin x.states.val) := (x.rows i).labels

def menus (x : Frame) (i : Fin x.states.val) (j : Fin x.players.val) : Menu x.states.val :=
  ⟨(x.rows i).moves j,(x.rows i).positive j⟩

/-- Build one image, then expose its indexed reads as a frame. -/
def view (x : Frame) : Frame :=
  let read := get (labels x) (menus x)
  let first : Fin x.players.val := ⟨0,x.players.property⟩
  { x with rows := fun i =>
    ⟨(read i first).1,fun j => (read i j).2.val,fun j => (read i j).2.property⟩ }

theorem view_eq (x : Frame) : view x = x := by
  simp only [view,get_eq,labels,menus]

theorem packed_read (x : Frame) (i : Fin x.states.val) (j : Fin x.players.val) :
    get (labels x) (menus x) i j =
      ((Field.pack ((List.finRange x.states.val).map x.rows) (by simp) i).labels,
       Field.pack ((List.finRange x.players.val).map (menus x i)) (by simp) j) := by
  rw [Field.pack_map,Field.pack_map,get_eq]
  rfl

def executeFlat (w : Word) : Receipt × Nat :=
  let prepared := prepareFrame w
  let j := prepared.1
  let t := j.trace
  let out : Receipt := match t.out.1 with
    | none => ⟨⟨.malformed,{ fields := t.out.2 },t.bits,t.slots⟩,j.work⟩
    | some (g,u) =>
      let q := treeUsing (cached g.atoms) g.game.players.val (u.length / 3) 1 u
      let z := q.trace
      let fields := t.out.2 + z.out.2
      let a := if answer z.out then process (view g.game) u fields
        else (.malformed, { fields, suffixCells := u.length+1 })
      ⟨⟨a.1,a.2,t.bits+z.bits,t.slots⟩,add j.work q.work⟩
  (out,prepared.2)

theorem execute_eq (w : Word) : executeFlat w = Header.execute w := by
  simp only [executeFlat,Header.execute]
  cases (prepareFrame w).1.trace.out.1 with
  | none => rfl
  | some v => cases v; simp only [view_eq]

theorem result (w : Word) : (executeFlat w).1.report.result = run w := by
  rw [execute_eq,Header.result_eq]

theorem size_input (x : Frame) (r : Word) :
    (layout (labels x) (menus x)).store.data.size ≤ (frame.bits x ++ r).length := by
  rw [size_eq,← slots_exact x r]
  exact Nat.le_trans (tight_slots _) (bits_range _).2

theorem read_bound (x : Frame) (u : Word) (i : Fin x.states.val) (j : Fin x.players.val) :
    (access (layout (labels x) (menus x)) i.val j.val).2.1 ≤
      2 * bits (frame.bits x ++ u).length := by
  rw [access_ok]
  apply Nat.mul_le_mul_left
  have h := size_input x u
  rw [size_eq] at h
  exact (indexWidth_le_iff ..).mpr ⟨indexWidth_pos _,
    Nat.le_trans (Nat.succ_le_succ h) (indexWidth_fits _)⟩

end ATL.Encoding.Listed.Wire.Pull.Directory
