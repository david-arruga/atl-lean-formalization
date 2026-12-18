import ATL.Complexity.HardUpdate

/-! The clock decrements. Position updates decrement, copy or increment
according to the selected predecessor branch. -/
namespace ATL.Complexity.HardTemporal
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
open HardBitField
open HardAtomPrint
open HardStatic

def clock (n a k : Nat) :=
  let atom := fixed n a k .time
  HardUpdate.program n a k .time (alt atom (inv atom)) (HardCarry.change n a k .time false)

def move (n a k : Nat) (b : Branch) :=
  let val := match b with
    | .left => HardCarry.change n a k .place false
    | .center => outer n a k .place
    | .right => HardCarry.change n a k .place true
  HardUpdate.program n a k .place (tagCode n a k b).farther.farther val

def movement (n a k : Nat) :=
  many (HardSeedPrint.center n a k) (move n a k) (enumerate branches)

variable (room : Room n a k c w) (s : RowState c k w t 0 0 0)
include room s

theorem clock_ok : Prints I G t (clock n a k) (HardStep.clock (N).time D) := by
  apply HardUpdate.run (val := fun j => HardField.change (N).time j false) room s .time
  · intro j u bank
    have atom := fixed_ok room bank .time
    exact choice atom (negative atom)
  · intro j lt u bank
    exact HardCarry.change_ok room bank .time false lt

theorem move_ok (b : Branch) :
    Prints I G t (move n a k b) (HardStep.move (N).place D (.atom ((N).tag b)) b) := by
  unfold move HardStep.move
  apply HardUpdate.run room s .place
  · intro j u bank
    exact lower bank (tag_ok bank.bank room I b)
  · intro j lt u bank
    cases b
    · exact HardCarry.change_ok room bank .place false lt
    · exact outer_ok room bank .place lt
    · exact HardCarry.change_ok room bank .place true lt

theorem movement_ok : Prints I G t (movement n a k) (HardRules.movement N D) :=
  allList _ (lower s (tag_ok s.bank room I .center)) (move_ok room s)

theorem table_ok (M : Machine n a) :
    Prints I G t (HardStaticRule.table M k).farther.farther (HardTriple.localCheck M N) :=
  lower s (HardStaticRule.table_ok s.bank room I M)

end ATL.Complexity.HardTemporal
