import ATL.Encoding.ListedRequestBill

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

open Header Local GameCost

structure TraceLog where
  external : Log := []
  internal : Log := []
  charge : Nat := 0
  pairs : Nat := 0
  deriving Repr, DecidableEq

def observed (mode : Mode) (x : Frame) : TraceLog :=
  ⟨requests mode x,localReads mode x,cost x (requests mode x),once x⟩

def summarize (x : Frame) (u : Word) (fields : Nat) (all : List Output) : Result × Meter :=
  let rs := all.map Prod.fst
  let output := assemble x u rs
  (output, {
    fields
    suffixCells := u.length + 1
    directories := x.states.val * (x.players.val + 1)
    menuVisits := (all.map fun r => r.2.1).sum
    profileCells := (all.map fun r => r.2.2).sum
    inspections := (rs.map Row.Report.inspections).sum
    rowBits := (rs.map fun r => r.bits.length).sum
    outputBits := output.width })

def stage (mode : Mode) (x : Frame) (u : Word) (fields : Nat) :
    (Result × Meter) × TraceLog :=
  let batchRows := rows mode x
  let ext := batchRows.flatMap Record.external
  (summarize x u fields (batchRows.map Record.output),
   ⟨ext,batchRows.flatMap Record.internal,ext.length * unitCost x,once x⟩)

theorem stage_eq (mode : Mode) (x : Frame) (u : Word) (fields : Nat) :
    stage mode x u fields = (process x u fields,observed mode x) := by
  simp only [stage,outputs,observed,cost_exact _ _ (requests_valid _ _)]
  rfl

def execute (mode : Mode) (w : Word) : (Receipt × Nat) × TraceLog :=
  let prepared := prepareFrame w
  let j := prepared.1
  let t := j.trace
  match t.out.1 with
  | none => ((⟨⟨.malformed,{ fields := t.out.2 },t.bits,t.slots⟩,j.work⟩,prepared.2),{})
  | some (g,u) =>
    let q := treeUsing (cached g.atoms) g.game.players.val (u.length / 3) 1 u
    let z := q.trace
    let fields := t.out.2 + z.out.2
    let a := if answer z.out then stage mode g.game u fields
      else ((.malformed, { fields, suffixCells := u.length+1 }),{})
    ((⟨⟨a.1.1,a.1.2,t.bits+z.bits,t.slots⟩,add j.work q.work⟩,prepared.2),a.2)

theorem erase (m : Mode) (w : Word) :
    (execute m w).1 = Directory.executeFlat w := by
  rw [Directory.execute_eq]
  simp only [execute,Header.execute]
  cases (prepareFrame w).1.trace.out.1 with
  | none => rfl
  | some v =>
    cases v
    simp only [stage_eq]
    split <;> rfl

theorem result (m : Mode) (w : Word) : (execute m w).1.1.report.result = run w := by
  rw [erase,Directory.result]

theorem front_matches (w : Word) :
    ((prepareFrame w).1.trace.out.1.map (fun v => (v.1.game,v.2))) = (frame.run w).1 := by
  rw [← (front_ok w).erase,← (frame_ok w).erase,← frame_eq]
  rfl

theorem log_eq (m : Mode) (w : Word) :
    (execute m w).2 = match (frame.run w).1 with
      | none => {}
      | some (x,u) => if answer (formulaPass x u) then observed m x else {} := by
  rw [← front_matches]
  simp only [execute]
  cases (prepareFrame w).1.trace.out.1 with
  | none => rfl
  | some v =>
    obtain ⟨g,u⟩ := v
    simp only [Option.map_some,tree_eq,stage_eq]
    have eq : (queryJ g.game u).trace.out = formulaPass g.game u := by
      rw [(query_cost ..).erase,(query_ok ..).erase]
    unfold queryJ at eq
    rw [eq]
    split <;> rfl

theorem encoded (m : Mode) (x : Source) :
    (execute m (encode x)).2 = observed m (prefixOf x) := by
  have yes := (syntax_iff (prefixOf x) (putTree x.formula [])).mpr ⟨x.formula,rfl⟩
  simp only [log_eq,encode,Field.roundTrip,yes,if_true]

theorem malformed (m : Mode) (w : Word) (bad : decode w = none) :
    (execute m w).2 = {} := by
  have h := (malformed_iff w).mpr bad
  rw [log_eq]
  unfold run at h
  cases e : (frame.run w).1 with
  | none => rfl
  | some v =>
    cases v
    simp only [e] at h
    split at h
    · split at h <;> contradiction
    · rename_i no; simp [no]

end ATL.Encoding.Listed.Wire.Pull.Schedule
