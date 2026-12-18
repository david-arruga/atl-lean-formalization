import ATL.Complexity.HardBitField

/-! The inner loop prints all lower bits of an increment or decrement.
The empty conjunction is the terminal tautology, including at bit zero. -/
namespace ATL.Complexity.HardCarry
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator HardAtomSpace OutputLoop
open HardLiveAtom HardRowBank HardCompose
variable {c k n a : Nat} {w xs : Word} {t u : Tape} {j x : Nat}
local notation "D" => span k w.length
local notation "N" => names n a D
local notation "W" => widthAt c w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardCounter HardLogic
variable {p : Nat}
open HardBitField HardAtomPrint

def fold (b : Axis) (test R base : Routine) :=
  HardAtomPrint.seq (HardNested.loop b (HardFoldMachine.item R) test) (alt base (inv base))

theorem fold_ok {b : Axis} {limit : Nat} {test R base : Routine}
    {v : Fin p} {body : Nat → F p}
    (s : Live c k w t x 0 b) (fit : limit < 2^W)
    (check : ∀ j, ∀ u, Live c k w u x j b → Call I G test u u (decide (j = limit)) [])
    (emit : ∀ j < limit, ∀ u, Live c k w u x j b → Prints I G u R (body j))
    (endAtom : Prints I G t base (.atom v)) :
    Prints I G t (fold b test R base) (every v (List.range limit) body) := by
  rw [Prints,HardFoldMachine.fields]
  apply seq_run _ (choice endAtom (negative endAtom))
  apply HardNested.run fit check _ s
  intro l lt u bank
  exact seq_run (literal_run I G u HardFirstAtom.introBits)
    (seq_run (emit l lt u bank) (literal_run I G u HardDeadline.negBits))

def uniform (n a k : Nat) (b : Kind) (up : Bool) :=
  let atom := inner n a k b
  fold .inner HardMirror.equal (if up then atom else inv atom) (fixed n a k b)

def change (n a k : Nat) (b : Kind) (up : Bool) :=
  let atom := outer n a k b
  let low := uniform n a k b up
  pair (arrow low (inv atom)) (arrow (inv low) atom)

variable (room : Room n a k c w) (s : RowState c k w t 0 x 0)
include room s

theorem uniform_ok (b : Kind) (up : Bool) (lt : x < D+extra b) :
    Prints I G t (uniform n a k b up) (HardField.uniform (field N b) x up) := by
  apply fold_ok (x := x) (b := .inner) s (Nat.lt_trans lt (fit room b))
    (fun _ _ bank => HardMirror.equal_run bank) _ (fixed_ok room s b)
  intro j hj u bank
  have atom := inner_ok room bank b (Nat.lt_trans hj lt)
  cases up
  · exact negative atom
  · exact atom

theorem change_ok (b : Kind) (up : Bool) (lt : x < D+extra b) :
    Prints I G t (change n a k b up) (HardField.change (field N b) x up) := by
  have atom := outer_ok room s b lt
  have low := uniform_ok room s b up lt
  exact HardCompose.conjunction (HardCompose.implies low (negative atom))
    (HardCompose.implies (negative low) atom)

end ATL.Complexity.HardCarry
