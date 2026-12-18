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
end ATL.Checks.ListedATS
