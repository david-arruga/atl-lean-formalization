import ATL.Complexity.TransportMotion

/-! Copy the instruction mask in reverse order. A bit is held in the
control, and the cursor is independent of the growing destination.
The two windows may overlap. The query scratch track starts with two
pins and ends completely blank. -/
namespace ATL.Complexity.MaskShuttle
open DecisionLink TrackProduct QueryTransport QueryView MenuCarry Encoding

abbrev Cell := Symbol total
abbrev Q := Fin 9
def go (b : Bool) : Q := if b then 3 else 2
def fill (b : Bool) : Q := if b then 5 else 4

def cell (x : FieldCell.Big) (m : Symbol 3) (p : Symbol 72) : Cell :=
  pack (pack x m) p

def machine : Machine 9 total where
  start := 0
  answer p := if p == 8 then some true else none
  transition p z :=
    let (u,pin) := read width 72 z
    let (x,m) := read 864 3 u
    if p == 0 then
      if pin == .input true then ⟨1,cell x m .blank,.left⟩ else ⟨0,z,.right⟩
    else if p == 1 then
      if pin == .input false then ⟨7,cell x m .blank,.left⟩
      else ⟨go ((FieldCell.read x).2 == .input true),cell x m (.input true),.left⟩
    else if p == 2 || p == 3 then
      if m == stopCell then ⟨fill (p == 3),z,.right⟩ else ⟨p,z,.left⟩
    else if p == 4 || p == 5 then
      if m == .blank then ⟨6,cell x (.input (p == 5)) pin,.left⟩ else ⟨p,z,.right⟩
    else if p == 6 then
      if m == stopCell then ⟨0,z,.right⟩ else ⟨6,z,.left⟩
    else if m == stopCell then ⟨8,z,.stay⟩ else ⟨7,z,.left⟩

def pins (l : Int) (cursor : Option Int) : Tape 72 := fun j =>
  if cursor = some j then .input true else if j = l then .input false else .blank

structure Setup where
  guardPos : Int
  stop : Int
  fence : Int
  data : Tape 864
  gap : guardPos < stop
  sep : stop < fence

variable (d : Setup) (w : Word) (c : Option Int)
def row := MenuWindow.layout d.guardPos d.stop w false
def stage : Tape total := fun j => cell (d.data j) (row d w j) (pins d.fence c j)

theorem atStop : row d w d.stop = stopCell := by
  simp [row,MenuWindow.layout,Ne.symm (Int.ne_of_lt d.gap)]

theorem past (i : Int) (h : d.stop < i) :
    row d w i = Machine.initialTape w (i-d.stop-1) := by
  have := d.gap
  simp [row,MenuWindow.layout,show i ≠ d.guardPos by omega,show i ≠ d.stop by omega,
    show ¬ i < d.stop by omega]

theorem miss (i : Int) (h : d.stop < i) : row d w i ≠ stopCell := by
  rw [past d w i h,Machine.initialTape]
  split
  · exact nofun
  · cases w[(i-d.stop-1).toNat]? <;> exact nofun

theorem full (i : Int) (l : d.stop < i) (h : i ≤ d.stop+w.length) :
    row d w i ≠ .blank := by
  rw [past d w i l,Machine.initialTape,if_neg (by omega),List.getElem?_eq_getElem (by omega)]
  exact nofun

theorem vacant : row d w (d.stop+w.length+1) = .blank := by
  rw [past d w _ (by omega),Machine.initialTape,if_neg (by omega),List.getElem?_eq_none (by omega)]

theorem extend (b : Bool) : row d (w ++ [b]) (d.stop+w.length+1) = .input b := by
  rw [past d _ _ (by omega),Machine.initialTape,if_neg (by omega),
    show (d.stop+w.length+1-d.stop-1).toNat = w.length by omega]
  simp

theorem rest (b : Bool) (j : Int) (ne : j ≠ d.stop+w.length+1) :
    row d (w ++ [b]) j = row d w j := by
  by_cases h : d.stop < j
  · rw [past d _ j h,past d _ j h,Machine.initialTape,Machine.initialTape]
    by_cases g : (j-d.stop-1).toNat < w.length
    · rw [List.getElem?_append_left g]
    rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  simp [row,MenuWindow.layout,Machine.initialTape,show j-d.stop-1 < 0 by omega]

end ATL.Complexity.MaskShuttle
