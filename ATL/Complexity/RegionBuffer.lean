import ATL.Complexity.RowTraversal

/-! A partially filled region aligned with the top stack frame.
The index of the first filled slot is a proof parameter only. -/
namespace ATL.Complexity.RegionBuffer
open Encoding RegionPass DecisionLink TrackProduct
abbrev width := size 1 ReturnPins.width
abbrev Big := Symbol width
abbrev Inner := Tape ReturnPins.width
abbrev pin : Symbol 1 := .work 0
def blank : Tape 1 := fun _ => .blank
def ink (z : Big) := (read 1 ReturnPins.width z).1
def inner (z : Big) := (read 1 ReturnPins.width z).2
def src (v : Symbol ReturnPins.width) := ReportShuttle.src (read 0 PinEntry.alphabet v).2
def mark (i : Nat) (a : Tape 1) : Tape 1 := fun k => if k = i then pin else a k

variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

def suffix (u : Vector Bool Q) (n : Nat) : Tape 1 := fun j =>
  if h : L+n ≤ j ∧ j < L+Q then .input (u.get ⟨(j-L).toNat,by omega⟩) else .blank

variable (u : Vector Bool x.states.val)
local notation "S" => suffix x r st u

theorem empty : S Q = blank := by
  funext j
  rw [suffix,dif_neg (by omega)]; rfl

theorem value (n : Nat) (lt : n < Q) : S n (L+n) = .input u[n] := by
  simp [suffix,lt,show (L+n-L).toNat = n by omega]; rfl

theorem next (n : Nat) (j : Int) (ne : j ≠ L+n) : S n j = S (n+1) j := by
  unfold suffix
  split <;> split <;> first | rfl | omega

theorem free (n : Nat) : S (n+1) (L+n) = .blank := by
  rw [suffix,dif_neg (by omega)]

theorem unmarked (n : Nat) (j : Int) : S n j ≠ pin := by
  unfold suffix
  split <;> nofun

theorem nonnegative (n : Nat) (j : Int) (h : 0 ≤ j) : S n j = .blank := by
  have := ReportSource.gap x r st
  rw [suffix,dif_neg (by omega)]

theorem filled (n : Nat) (j : Int) (l : L+n ≤ j) (h : j < L+Q) :
    S n j ≠ .blank := by
  rw [suffix,dif_pos ⟨l,h⟩]; exact nofun

def On (v : Inner) := ∀ j, src (v j) = RegionTape.layout x (r :: st) j

theorem selected (s : Fin Q) : On x r st (ReturnPins.input x s (r :: st)) := by
  intro j
  simp only [src,ReturnPins.input,tape,unpack,DirectoryCall.input,BoundaryBoard.work,
    PinEntry.board,ReportShuttle.src,IndexedAtom.layoutAt,RowTrack.tape,RowTrack.unpack]

theorem clean : On x r st (RowSelect.clean x (r :: st)) := by
  intro j
  simp only [src,RowSelect.clean,tape,unpack,WorkReset.clean,ReportShuttle.src,
    IndexedAtom.layoutAt,RowTrack.tape,RowTrack.unpack]

end ATL.Complexity.RegionBuffer
