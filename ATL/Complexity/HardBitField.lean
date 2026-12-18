import ATL.Complexity.HardNested

/-! Indexed access to time and position atoms at either loop level. -/
namespace ATL.Complexity.HardBitField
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

inductive Kind where
  | time
  | place

def extra : Kind → Nat
  | .time => 0
  | .place => 2

def scale : Kind → Nat
  | .time => 0
  | .place => 1

def field (ns : Names n a p) : Kind → HardField.Field p
  | .time => ns.time
  | .place => ns.place

def fixed (n a k : Nat) (b : Kind) :=
  (HardAtom.program n a k (scale b) 0).farther.farther.farther

def inner (n a k : Nat) (b : Kind) := (HardLiveAtom.program n a k (scale b)).farther.farther
def outer (n a k : Nat) (b : Kind) := HardMirror.useIndex (HardLiveAtom.program n a k (scale b))

theorem fit (room : Room n a k c w) (b : Kind) : D+extra b < 2^W := by
  unfold Room count at room
  cases b <;> simp only [extra] <;> omega

variable (room : Room n a k c w)
include room

theorem fixed_ok (s : RowState c k w t j x 0) (b : Kind) :
    Prints I G t (fixed n a k b) (.atom (field N b 0)) := by
  rw [Prints,tree,HardDeadlineWord.atom,List.append_nil]
  have home := s.bank.valid.neighbours 4 (by decide)
  cases b
  · exact lower s (farther home home (HardAtom.time_run s.bank.ready room I 0 (by unfold span; omega)))
  · exact lower s (farther home home (HardAtom.place_run s.bank.ready room I 0 (by omega)))

theorem indexed (s : Bank c k w t j) (b : Kind) (lt : j < D+extra b) :
    Prints I (offset c 5 w) t (HardLiveAtom.program n a k (scale b)) (.atom (field N b j)) := by
  rw [Prints,tree,HardDeadlineWord.atom,List.append_nil]
  cases b
  · exact HardLiveAtom.time_run s I room lt
  · exact HardLiveAtom.place_run s I room lt

theorem inner_ok (s : RowState c k w t j x 0) (b : Kind) (lt : j < D+extra b) :
    Prints I G t (inner n a k b) (.atom (field N b j)) :=
  lower s (indexed room s.bank b lt)

theorem outer_ok (s : RowState c k w t 0 x 0) (b : Kind) (lt : x < D+extra b) :
    Prints I G t (outer n a k b) (.atom (field N b x)) :=
  HardMirror.run s fun _ bank => indexed room bank b lt

theorem check (s : RowState c k w t 0 x 0) (b : Kind) :
    Call I G (HardMirror.useIndex (HardLimit.test k (extra b))) t t (decide (x = D+extra b)) [] :=
  HardMirror.run s fun _ bank => HardLimit.check bank I _ (fit room b)

end ATL.Complexity.HardBitField
