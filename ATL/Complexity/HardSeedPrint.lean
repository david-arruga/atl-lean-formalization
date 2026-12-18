import ATL.Complexity.HardRowLoop

/-! Initial symbols, the head at address zero and the default blank
clause. The same row loop is used for the positive and negative lists. -/
namespace ATL.Complexity.HardSeedPrint
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w
open HardAtomPrint HardAtomMarker
local notation "N" => names n a D
variable {j : Nat}
local notation "A" => offset c 5 w
open HardLiveAtom
open HardCompose HardTriple HardRules
variable {x y : Nat} {v : Tape}
local notation "B" => offset c 6 w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardRowBank
open HardLogic HardStatic

def center (n a k : Nat) := (tagCode n a k .center).farther.farther
def symbol (k : Nat) (v : Cell n a) := (cellCode k v).farther.farther

def start (M : Machine n a) (k : Nat) :=
  HardRowProbe.inspect fun zero b =>
    symbol k (HardEmitSeed.entry M (if zero then 0 else 1) b)

def allRows (n a k : Nat) (R : Routine) :=
  HardAtomPrint.seq (HardRowLoop.loop (HardFoldMachine.item R))
    (alt (center n a k) (inv (center n a k)))

def program (M : Machine n a) (k : Nat) :=
  let addr := HardAddressWord.program n a k
  pair (allRows n a k (arrow addr (start M k)))
    (arrow (inv (inv (allRows n a k (inv addr))))
      (symbol k (⟨.blank,none⟩ : Cell n a)))

variable (room : Room n a k c w)
include room

theorem symbol_ok (s : RowState c k w t 0 x 0) (v : Cell n a) :
    Prints I G t (symbol k v) (.atom ((N).cell v)) :=
  lower s (cell_ok s.bank room I v)

theorem start_ok (s : RowState c k w t 0 x 0) (M : Machine n a) :
    Prints I G t (start M k) (.atom ((N).cell (HardSeed.start M w x))) := by
  apply HardRowProbe.inspect_run s
  rw [← HardEmitSeed.entry_ok]
  have eq : HardEmitSeed.entry M (if decide (x = 0) then 0 else 1) w[x]? =
      HardEmitSeed.entry M x w[x]? := by
    by_cases h : x = 0 <;> simp [HardEmitSeed.entry,h]
  rw [eq]
  exact symbol_ok room s _

theorem all_ok {R : Routine} {f : Nat → F P} (s : RowState c k w t 0 0 0)
    (send : ∀ l ≤ w.length, ∀ u, RowState c k w u 0 l 0 → Prints I G u R (f l)) :
    Prints I G t (allRows n a k R) (every ((N).tag .center) (List.range (w.length+1)) f) := by
  have base : Prints I G t (center n a k) (.atom ((N).tag .center)) :=
    lower s (tag_ok s.bank room I .center)
  rw [Prints,HardFoldMachine.fields]
  apply seq_run _ (choice base (negative base))
  apply HardRowLoop.run (by unfold Room count span at room; omega) _ s
  intro l le u bank
  exact seq_run (literal_run I G u HardFirstAtom.introBits)
    (seq_run (send l le u bank) (literal_run I G u HardDeadline.negBits))

theorem run (s : RowState c k w t 0 0 0) (M : Machine n a) :
    Prints I G t (program M k) (HardSeed.seed M N D w) := by
  unfold program HardSeed.seed
  apply HardCompose.conjunction
  · apply all_ok room s
    intro l le u bank
    exact HardCompose.implies (HardAddressWord.run room bank le) (start_ok room bank M)
  · apply HardCompose.implies _ (symbol_ok room s _)
    apply negative
    apply negative
    apply all_ok room s
    intro l le u bank
    exact negative (HardAddressWord.run room bank le)

end ATL.Complexity.HardSeedPrint
