import ATL.Complexity.MaskBoundary

/-! Enter at an indexed operator. The two mask pins are written on
scratch cells, leaving every indexed stack symbol intact. -/
namespace ATL.Complexity.PinEntry
open DecisionLink TickPath TrackProduct TransportMotion MaskBoundary QueryTransport
  Encoding QueryView

abbrev alphabet := size 45 total
def pin (z : Symbol alphabet) (b : Bool) : Symbol alphabet :=
  let p := read 45 total z
  pack p.1 (pack (read width 72 p.2).1 (.input b : Symbol 72))

def header (z : Symbol alphabet) :=
  let p := read 45 total z
  let v := (read width 72 p.2).1
  (FieldCell.read (read 864 3 v).1).1.saved == some true

def machine : Machine 6 alphabet where
  start := 0
  answer p := if p == 5 then some true else none
  transition p z :=
    if p == 0 then ⟨1,z,.right⟩
    else if p == 1 then ⟨2,z,.right⟩
    else if p == 2 then ⟨3,pin z false,.right⟩
    else if p == 3 then
      if edge (read 45 total z).1 then ⟨4,pin z true,.left⟩ else ⟨3,z,.right⟩
    else if header z then ⟨5,z,.stay⟩ else ⟨4,z,.left⟩

variable (s : Tape 45) (v : Tape width) (i : Int)
def board (t : Tape 72) := tape s (tape v t)
def leftPin := board s v (MaskShuttle.pins (i+2) none)
def both (k : Nat) := board s v (MaskShuttle.pins (i+2) (some (i+2+k+1)))

theorem enter :
    Path machine ⟨0,i,board s v blank⟩ 3 ⟨3,i+3,leftPin s v i⟩ := by
  have a : Path machine ⟨0,i,board s v blank⟩ 1 ⟨1,i+1,board s v blank⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl rfl
  have b : Path machine ⟨1,i+1,board s v blank⟩ 1 ⟨2,i+1+1,board s v blank⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl rfl
  have c : Path machine ⟨2,i+2,board s v blank⟩ 1
      ⟨3,i+2+Motion.right.offset,leftPin s v i⟩ := by
    apply write rfl
    · simp [machine,pin,board,tape,unpack,leftPin,MaskShuttle.pins]
    · intro j ne
      simp [board,tape,leftPin,MaskShuttle.pins,ne,blank]
  rw [show i+1+1 = i+2 by omega] at b
  rw [show i+2+Motion.right.offset = i+3 by simp [Motion.offset]; omega] at c
  exact join (join a b) c

theorem scan (k : Nat) (miss : ∀ j, i+3 ≤ j → j < i+3+k → edge (s j) = false)
    (hit : edge (s (i+3+k)) = true) :
    Path machine ⟨3,i+3,leftPin s v i⟩ (k+1) ⟨4,i+2+k,both s v i k⟩ := by
  have p : Path machine ⟨3,i+3,leftPin s v i⟩ k ⟨3,i+3+k,leftPin s v i⟩ := by
    apply TransportMotion.right _ _ rfl
    intro j l u
    simp [machine,leftPin,board,tape,unpack,miss j l u]
  have a : Path machine ⟨3,i+3+k,leftPin s v i⟩ 1
      ⟨4,i+3+k+Motion.left.offset,both s v i k⟩ := by
    apply write rfl
    · simp [machine,pin,board,tape,unpack,leftPin,both,MaskShuttle.pins,hit,
        show i+2+k+1 = i+3+k by omega]
    · intro j ne
      simp [board,tape,leftPin,both,MaskShuttle.pins,show i+2+k+1 ≠ j by omega]
  rw [show i+3+k+Motion.left.offset = i+2+k by simp [Motion.offset]; omega] at a
  exact join p a

theorem rewind (k : Nat) (h : Int) (le : h ≤ i+2+k)
    (detect : ∀ j, header (both s v i k j) = true ↔ j = h) :
    Path machine ⟨4,i+2+k,both s v i k⟩ ((i+2+k-h).toNat+1) ⟨5,h,both s v i k⟩ := by
  refine join (descend _ _ le rfl ?_) ?_
  · intro j l _
    simp [machine,detect,show j ≠ h by omega]
  · have a := InputCursor.unchanged (M := machine) (s := both s v i k) (p := 4) (q := 5)
      (i := h) (m := .stay) rfl rfl (by simp [machine,detect])
    rwa [show h+Motion.stay.offset = h by simp [Motion.offset]] at a

end ATL.Complexity.PinEntry
