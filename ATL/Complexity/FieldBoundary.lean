import ATL.Complexity.FieldLift

/-! A neighbour may contain a data bit or be the first blank after
the word. A temporary substitution retains its original content. -/
namespace ATL.Complexity.FieldBoundary
open Encoding DecisionLink FieldCell RegionPass HitField

def save : FieldCell.Cell → Option Bool
  | .input b => some b
  | _ => none

def restore (x : Big) : Big :=
  let (a,_) := read x
  pack {a with saved := none} (a.saved.elim .blank Symbol.input)

def replace (y : FieldCell.Cell) (x : Big) : Big :=
  let (a,z) := read x
  pack {a with saved := save z} y

def set (a : Layer) (s : Tape 21) (i : Int) : Layer :=
  fun k => if k = i then {(a k) with saved := save (s k)} else a k

def swap (a : Layer) (s : Tape 21) (i : Int) (y : FieldCell.Cell) :=
  FieldCell.tape (set a s i) (RegionTape.write s i y)

theorem atSite (a : Layer) (s : Tape 21) (i : Int) (y : FieldCell.Cell) :
    swap a s i y i = replace y (FieldCell.tape a s i) := by
  simp [swap,FieldCell.tape,set,RegionTape.write,replace,unpack]

theorem outside (a : Layer) (s : Tape 21) (i : Int) (y : FieldCell.Cell) (k : Int) (ne : k ≠ i) :
    swap a s i y k = FieldCell.tape a s k := by
  simp [swap,FieldCell.tape,set,RegionTape.write,ne]

theorem undo (a : Layer) (s : Tape 21) (i : Int) (y : FieldCell.Cell) (clear : (a i).saved = none)
    (raw : (save (s i)).elim .blank Symbol.input = s i) :
    restore (swap a s i y i) = FieldCell.tape a s i := by
  rw [atSite,restore,replace,FieldCell.tape,unpack,unpack]
  simp only [raw]
  rw [← clear]

theorem raw {q : Nat} (w : Word) (r : Report q) (i : Int) :
    (save (source w r i)).elim .blank Symbol.input = source w r i := by
  unfold source Machine.initialTape
  split
  · split <;> rfl
  · split
    · rfl
    · cases w[i.toNat]? <;> rfl

end ATL.Complexity.FieldBoundary
