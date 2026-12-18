import ATL.Complexity.FixedUpdate

/-! The clock decrements. Position updates decrement, copy or increment
according to the selected predecessor branch. -/
namespace ATL.Complexity.FixedTemporal
variable (r : Nat)
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator HardAtomSpace OutputLoop
open HardLiveAtom HardRowBank FixedCompose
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
open HardCompose (many alt inv)
open FixedWire

def clock (n a k : Nat) :=
  let atom := fixed n a k .time
  FixedUpdate.program r n a k .time (alt atom (inv atom)) (HardCarry.change n a k .time false)

def move (n a k : Nat) (b : Branch) :=
  let val := match b with
    | .left => HardCarry.change n a k .place false
    | .center => outer n a k .place
    | .right => HardCarry.change n a k .place true
  FixedUpdate.program r n a k .place (tagCode n a k b).farther.farther val

def movement (n a k : Nat) :=
  many (HardSeedPrint.center n a k) (move r n a k) (enumerate branches)

variable (room : Room n a k c w) (s : RowState c k w t 0 0 0)
include room s

theorem clock_ok : Prints r I G t (clock r n a k) (HardStep.clock (N).time D) := by
  apply FixedUpdate.run (val := fun j => HardField.change (N).time j false) room s .time
  · intro j u bank
    have atom := FixedCompose.atom (r := r) (fixed_ok room bank .time)
    exact choice atom (negative atom)
  · intro j lt u bank
    exact lift (HardCarry.change_ok room bank .time false lt) (by
        simp [HardField.change,HardField.flip,HardField.uniform,both,imp,Plain,fold,lit])

theorem move_ok (b : Branch) :
    Prints r I G t (move r n a k b) (HardStep.move (N).place D (.atom ((N).tag b)) b) := by
  unfold move HardStep.move
  apply FixedUpdate.run room s .place
  · intro j u bank
    exact atom (lower bank (tag_ok bank.bank room I b))
  · intro j lt u bank
    cases b
    · exact lift (HardCarry.change_ok room bank .place false lt) (by
        simp [HardField.change,HardField.flip,HardField.uniform,both,imp,Plain,fold,lit])
    · exact atom (outer_ok room bank .place lt)
    · exact lift (HardCarry.change_ok room bank .place true lt) (by
        simp [HardField.change,HardField.flip,HardField.uniform,both,imp,Plain,fold,lit])

theorem movement_ok : Prints r I G t (movement r n a k) (HardRules.movement N D) :=
  allList _ (atom (lower s (tag_ok s.bank room I .center))) (move_ok r room s)

theorem table_ok (M : Machine n a) :
    Prints r I G t (FixedTable.table r M k).farther.farther (HardTriple.localCheck M N) :=
  lower s (FixedTable.table_ok r s.bank room I M)

end ATL.Complexity.FixedTemporal
