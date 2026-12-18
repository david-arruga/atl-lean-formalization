import ATL.Encoding.ListedBinary
import ATL.Encoding.ListedPrepare

/-! Executable counters on arbitrary source words. The cached row reader
shares the list of reports for validation, serialization and accounting.
These are event counts, with individual field and bit costs kept distinct. -/
namespace ATL.Encoding.Listed.Wire
open ScanCost GameCost

structure Meter where
  fields : Nat
  suffixCells : Nat := 0
  directories : Nat := 0
  menuVisits : Nat := 0
  profileCells : Nat := 0
  inspections : Nat := 0
  rowBits : Nat := 0
  outputBits : Nat := 0
  deriving Repr, DecidableEq

def Meter.total (m : Meter) : Nat :=
  m.fields + m.suffixCells + m.directories + m.menuVisits +
    m.profileCells + m.inspections + m.rowBits + m.outputBits

def Result.width : Result → Nat
  | .emitted w => w.length
  | _ => 0

def batch (x : Frame) :=
  (List.finRange x.states.val).map fun s => (x.rows s).prepared

def assemble (x : Frame) (u : Word) (rs : List Row.Report) : Result :=
  if rs.all Row.Report.ok then
    .emitted (Block.positive.bits x.players ++ (Block.positive.bits x.atoms ++
      (Block.positive.bits x.states ++ ((Block.index x.states.val).bits x.start ++
      (rs.flatMap Row.Report.bits ++ u)))))
  else .invalidIntersection

def process (x : Frame) (u : Word) (fields : Nat) : Result × Meter :=
  let all := batch x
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

def execute (w : Word) : Result × Meter :=
  let front := frame.run w
  match front.1 with
  | none => (.malformed, { fields := front.2 })
  | some (x,u) =>
    let test := formulaPass x u
    let fields := front.2 + test.2
    if answer test then process x u fields
    else (.malformed, { fields, suffixCells := u.length + 1 })

theorem batch_eq (x : Frame) :
    (batch x).map Prod.fst = (List.finRange x.states.val).map fun s => (x.rows s).run := by
  simp [batch, List.map_map, Function.comp_def, Row.prepared_eq]

theorem process_result (x : Frame) (u : Word) (fields : Nat) :
    (process x u fields).1 = match finish x u with
      | none => .invalidIntersection
      | some v => .emitted v := by
  simp only [process, batch_eq, assemble, finish]
  split <;> rfl

theorem erasure (w : Word) : (execute w).1 = run w := by
  unfold execute run
  dsimp only
  cases h : (frame.run w).1 with
  | none => rfl
  | some pair =>
    obtain ⟨x,u⟩ := pair
    dsimp only
    split
    · exact process_result ..
    · rfl

theorem fields_eq (w : Word) : (execute w).2.fields = (validate w).2 := by
  unfold execute validate step
  dsimp only
  cases (frame.run w).1 with
  | none => rfl
  | some pair =>
    obtain ⟨x,u⟩ := pair
    dsimp only
    split <;> rfl

theorem output_eq (w : Word) : (execute w).2.outputBits = (run w).width := by
  rw [← erasure]
  unfold execute
  dsimp only
  cases (frame.run w).1 with
  | none => rfl
  | some pair =>
    obtain ⟨x,u⟩ := pair
    dsimp only
    split <;> rfl

theorem process_on (x : Source) :
    execute (encode x) =
      process (prefixOf x) (putTree x.formula []) (validate (encode x)).2 := by
  have yes := (syntax_iff (prefixOf x) (putTree x.formula [])).mpr ⟨x.formula,rfl⟩
  unfold execute validate step encode
  simp only [Field.roundTrip, yes, if_true]

theorem menu_total (x : Source) :
    (execute (encode x)).2.menuVisits = x.menuEntries + x.states.val*x.players.val := by
  have aux (ss : List (Fin x.states.val)) :
      (ss.map fun s => choices (x.rows s).menus + x.players.val).sum =
        (ss.map fun s => choices (x.rows s).menus).sum + ss.length * x.players.val := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        List.length_cons, Nat.succ_mul]
      omega
  rw [process_on]
  simp only [process, prefixOf, batch, List.map_map, Function.comp_def,
    Row.prepared_eq, aux, List.length_finRange, Source.menuEntries, Source.total]

theorem profile_total (x : Source) :
    (execute (encode x)).2.profileCells = x.profileCells := by
  rw [process_on]
  simp only [process, prefixOf, batch, List.map_map, Function.comp_def,
    Row.prepared_eq, Source.profileCells, Source.total]

theorem inspection_total (x : Source) :
    (execute (encode x)).2.inspections = x.inspections := by
  rw [process_on]
  simp only [process, batch_eq, prefixOf, Source.inspections, Source.reports]

theorem row_total (x : Source) :
    (execute (encode x)).2.rowBits = x.total (fun s => (x.rows s).run.bits.length) := by
  rw [process_on]
  simp only [process, batch_eq, prefixOf, Source.total, List.map_map, Function.comp_def]

end ATL.Encoding.Listed.Wire
