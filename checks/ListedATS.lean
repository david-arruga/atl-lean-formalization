import ATL.Encoding.ListedPickWitness
import ATL.Encoding.ListedStateBudget
import ATL.Encoding.ListedRadixForward
import ATL.Encoding.ListedMaskWork
import ATL.Encoding.ListedGrowth
import ATL.Encoding.ListedBudget

/-! Inspect the full path from lists to the existing binary model checker.
The row player chooses a pair of adjacent states and the column player
chooses a parity. The atom marks the even column. -/
namespace ATL.Checks.ListedATS
open Encoding Encoding.Listed

def grid (last : List (Fin 4)) (s : Fin 4) : Row 2 1 4 where
  labels := #v[decide (s.val % 2 = 0)]
  moves a := if a = 0 then [[0,1],[2,3]] else [[0,2],last]
  positive _ := by split <;> simp

def source (last : List (Fin 4)) (mask : Vector Bool 2) : Source where
  players := ⟨2, by decide⟩
  atoms := ⟨1, by decide⟩
  states := ⟨4, by decide⟩
  start := 3
  rows := grid last
  formula := .next mask (.atom 0)

def column := source [1,3] #v[false,true]
def row := source [1,3] #v[true,false]

def targets (r : Row 2 1 4) :=
  (fullProfiles r.menus).map fun j => (r.evaluate j).1

theorem order : targets (grid [1,3] 0) = [some 0, some 1, some 2, some 3] := by decide

/-- Only the last profile is malformed. -/
theorem late_failures :
    targets (grid [1] 0) = [some 0, some 1, some 2, none] ∧
    targets (grid [1,2,3] 0) = [some 0, some 1, some 2, none] := by decide

theorem rejected :
    (source [1] #v[false,true]).compile = none ∧
    (source [1,2,3] #v[false,true]).compile = none ∧
    (source [] #v[false,true]).compile = none := by decide +kernel

theorem repeated_membership :
    (source [1,3,3] #v[false,true]).compile = column.compile ∧
    column.inspections < (source [1,3,3] #v[false,true]).inspections := by decide +kernel

def summary (x : Source) :=
  (x.memberships, x.profileCells, x.inspections, x.compile.map List.length, x.compile.map modelCheck)

def late : Source := { column with
  rows := fun s => grid (if s.val = 3 then [1,2,3] else [1,3]) s }

theorem bad_last_row : late.compile = none := by decide +kernel

/-- State 1 is in the first proposal but excluded by the other player. -/
theorem incomplete :
    (resolve (q := 2) [[0,1],[0]]).1 = some 0 ∧
    (resolve (q := 2) [[0,1],[1,0]]).1 = none := by decide

theorem results :
    summary column = (32, 28, 752, some 81, some true) ∧
    summary row = (32, 28, 752, some 81, some false) := by decide +kernel

/-- info: (32, 28, 752, some 81, some true) -/
#guard_msgs in
#eval summary column

/-- info: (32, 28, 752, some 81, some false) -/
#guard_msgs in
#eval summary row

section
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem bad_fields :
    (Field.dest 3 |>.run [true,true]).1.isNone ∧
    ((Wire.menu 4).run [false]).1.isNone ∧
    (Wire.execute [false]).1 = .malformed ∧
    (Wire.execute []).1 = .malformed := by decide +kernel

theorem framing :
    (Wire.execute ((Wire.encode column).dropLast)).1 = .malformed ∧
    (Wire.execute (Wire.encode column ++ [false])).1 = .malformed := by decide +kernel

theorem binary_results :
    (Wire.encode column).length = 161 ∧
    Wire.decideWord (Wire.encode column) = some true ∧
    Wire.decideWord (Wire.encode row) = some false ∧
    (Wire.execute (Wire.encode column)).2 = ⟨66,10,12,24,28,752,60,81⟩ := by
  rw [Wire.process_on, Wire.decide_eq, Wire.decide_eq, Wire.check, Wire.check, Wire.run_encode, Wire.run_encode]
  simp only [Wire.process, Wire.batch_eq]
  decide +kernel

theorem repeated_index :
    let x := source [1,3,3] #v[false,true]
    (Wire.encode x).length = 173 ∧
    (Wire.execute (Wire.encode x)).1 = (Wire.execute (Wire.encode column)).1 ∧
    (Wire.execute (Wire.encode x)).2.inspections = 784 := by
  dsimp only
  rw [Wire.process_on, Wire.process_on]
  simp only [Wire.process, Wire.batch_eq]
  decide +kernel

theorem intersection_failures :
    (Wire.execute (Wire.encode (source [] #v[false,true]))).1 = .invalidIntersection ∧
    (Wire.execute (Wire.encode late)) =
      (.invalidIntersection, ⟨67,10,12,24,28,760,58,0⟩) := by
  rw [Wire.process_on, Wire.process_on]
  simp only [Wire.process, Wire.batch_eq]
  decide +kernel

open Wire.Growth in
theorem sizes :
    (Wire.encode (Wire.Growth.source 10)).length = 254 ∧
    (encodeGame (Wire.Growth.source 10).target).length = 2136 ∧
    (encodeGame (small 10)).length = 45 := by
  rw [source_length, target_size, small_length]
  decide

end
namespace InputPull
open Wire Wire.Pull

def prefixWord := Wire.frame.bits (prefixOf column)

def stats (w : Word) :=
  let t := Pull.compile w
  (t.bits,t.slots,t.previous.directories,t.total)

def cutRows := prefixWord.dropLast

def surplus := Wire.encode column ++ [true]

def guardStats (n : Nat) :=
  let u := chain n
  let t := u.length / 3
  ((legacy 1 1 t 1 u).2,(syntaxT 1 1 t 1 u).bits)



def outOfRange := putHeader 1 (putHeader 1 (putHeader 3 [true,true,false]))

theorem failed_count : stats [true,true,true] = (3,0,0,4) := by decide +kernel

theorem unused_pattern : stats outOfRange = (10,0,0,14) ∧
    (Pull.compile outOfRange).result = .malformed := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem discarded_directories :
    stats cutRows = (151,6,0,221) ∧
    stats prefixWord = (152,12,0,229) ∧
    stats surplus = (161,12,0,250) ∧
    (Pull.compile cutRows).result = .malformed ∧
    (Pull.compile prefixWord).result = .malformed ∧
    (Pull.compile surplus).result = .malformed := by decide +kernel

theorem guard_sizes (n : Nat) : guardStats n = (2*n*n+3*n,4*n+4) := by
  have h := separation n
  exact Prod.ext h.2.2.1 h.2.2.2

theorem guard_example : guardStats 100 = (20300,404) := guard_sizes 100

/-- info: [(161, 12, 12, 1194), (161, 12, 12, 1194), (164, 12, 12, 1123)] -/
#guard_msgs in
#eval [column,row,late].map fun x => stats (Wire.encode x)

/-- info: (20300, 404) -/
#guard_msgs in
#eval guardStats 100


open Wire.Pull.Local

def localStats (w : Word) :=
  let j := executeJ w
  (j.work.copies,j.work.indexCells,j.work.lengths,j.work.staged,
    j.work.conses,j.work.labelSlots,j.report.slots,j.total)

def emptyLastMenu := prefixWord.take 135 ++ [false]

def indexTry (bits : Word) :=
  let j := collect false (idx 3) 3 bits
  (j.trace.out.1.isNone,j.trace.bits,j.work)

theorem final_index :
    indexTry [false,false,true,false,true] =
      (true,5,⟨4,4,0,2,0,0⟩) ∧
    indexTry [false,false,true,false,true,true] =
      (true,6,⟨6,6,0,2,0,0⟩) ∧
    indexTry [false,false,true,false,false,true] =
      (false,6,⟨6,6,0,3,3,0⟩) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 512 in
theorem partial_lists :
    localStats cutRows = (68,64,24,56,50,4,6,487) ∧
    localStats emptyLastMenu = (62,58,24,52,48,4,6,448) ∧
    localStats prefixWord = (70,66,32,60,60,4,12,521) ∧
    (executeJ emptyLastMenu).report.result = .malformed ∧
    (executeJ cutRows).report.result = .malformed := by decide +kernel

/-- info: [(71, 67, 32, 60, 60, 4, 12, 1488), (73, 69, 32, 61, 61, 4, 12, 1423)] -/
#guard_msgs in
#eval [column,late].map fun x => localStats (Wire.encode x)

def preparedStats (w : Word) :=
  let t := Header.execute w
  (t.1 == Local.executeJ w,t.2,Header.reserved w)

/-- info: [(true, 22, 4902), (true, 22, 4902), (true, 22, 4922)] -/
#guard_msgs in
#eval [column,row,late].map fun x => preparedStats (Wire.encode x)

def directoryStats (w : Word) :=
  let t := Directory.executeFlat w
  (t == Header.execute w,t.1.report.slots,Directory.constructionReserve w)

/-- info: [(true, 12, 300), (true, 12, 300), (true, 12, 300), (true, 6, 48), (true, 12, 96)] -/
#guard_msgs in
#eval [Wire.encode column,Wire.encode row,Wire.encode late,cutRows,prefixWord].map directoryStats

def repeatedRow (s : Fin 4) : Row 2 1 4 where
  labels := (grid [1,3] s).labels
  moves a := if a = 0 then [[0,1],[2,3]] else [[0,2],[1,3],[1,3]]
  positive _ := by split <;> simp

def repeatedMenu : Source := { column with rows := repeatedRow }

def scheduleStats (w : Word) :=
  let d := Schedule.execute .direct w
  let b := Schedule.execute .buffered w
  (d.1 == b.1 && d.1 == Directory.executeFlat w && d.2.external == b.2.internal,
    d.2.external.length,b.2.external.length,d.2.charge,b.2.charge)

/-- info: [(true, 44, 8, 440, 80), (true, 44, 8, 440, 80), (true, 60, 8, 600, 80), (true, 44, 8, 440, 80)] -/
#guard_msgs in
#eval [column,source [1,3,3] #v[false,true],repeatedMenu,late].map fun x =>
  scheduleStats (Wire.encode x)

/-- info: [(true, 0, 0, 0, 0), (true, 0, 0, 0, 0), (true, 0, 0, 0, 0)] -/
#guard_msgs in
#eval [cutRows,prefixWord,surplus].map scheduleStats

/-- info: (800, 980) -/
#guard_msgs in
#eval (Schedule.extra .direct (Wire.encode column),Schedule.extra .buffered (Wire.encode column))

def profileStats (w : Word) :=
  let a := Path.meter .direct w
  (a == Path.meter .buffered w,a.nodes,a.options,a.projections,a.extra)

/-- info: [(true, 24, 16, 32, 112), (true, 36, 20, 48, 160), (true, 24, 16, 32, 112)] -/
#guard_msgs in
#eval [column,repeatedMenu,late].map fun x => profileStats (Wire.encode x)

/-- info: [(true, 0, 0, 0, 0), (true, 0, 0, 0, 0), (true, 0, 0, 0, 0)] -/
#guard_msgs in
#eval [cutRows,prefixWord,surplus].map profileStats

theorem radix_row_cost :
    Radix.rowCharge (grid [1,3] 0).menus = 41 ∧
    Radix.rowCharge (repeatedRow 0).menus = 46 := by decide +kernel

def radixStats (x : Source) :=
  let w := Wire.encode x
  (Radix.sourceCharge x,Radix.allowance .direct w,Radix.allowance .buffered w)

/-- info: [(164, 196, 196), (164, 196, 196), (184, 228, 228), (164, 196, 196)] -/
#guard_msgs in
#eval [column,row,repeatedMenu,late].map radixStats

/-- info: (5918, 6098) -/
#guard_msgs in
#eval (Radix.total .direct (Wire.encode column),Radix.total .buffered (Wire.encode column))

def equalityStats (x : Source) :=
  let w := encode x
  (StateWork.source x (fun _ _ => []),StateWork.allowance .direct w,
    StateWork.allowance .buffered w)

/-- info: [(1232, 18048, 18048), (1232, 18048, 18048), (1848, 27360, 27360), (1254, 18240, 18240)] -/
#guard_msgs in
#eval [column,row,repeatedMenu,late].map equalityStats

def selectionStats (x : Source) :=
  let w := encode x
  (Selection.source x (fun _ _ => []),Selection.allowance .direct w,
    Selection.allowance .buffered w)

/-- info: [(144, 960, 960), (144, 960, 960), (292, 2112, 2112), (144, 960, 960)] -/
#guard_msgs in
#eval [column,row,repeatedMenu,late].map selectionStats

end InputPull
end ATL.Checks.ListedATS
