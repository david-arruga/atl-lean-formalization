import ATL.Complexity.HardAddressLoop

/-! Exact address equality for each input position, including the final
blank at the word length. Both live counters are restored. -/
namespace ATL.Complexity.HardAddressWord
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
open HardAddressLoop

def loop (n a k : Nat) :=
  HardAtomPrint.seq HardRowCopy.program
    (HardAtomPrint.seq (RegisterLoop.untilTrue (HardAddressStep.program n a k))
      RootLoop.clear.farther.farther)

def program (n a k : Nat) :=
  let atom := (HardAtom.program n a k 1 0).farther.farther.farther
  HardAtomPrint.seq (loop n a k) (alt atom (inv atom))

theorem fit (k : Nat) (w : Word) (le : x ≤ w.length) : x < 2^(span k w.length+2) :=
  Nat.lt_of_le_of_lt (by unfold span; omega) Nat.lt_two_pow_self

theorem loop_run (room : Room n a k c w) (s : RowState c k w t 0 x 0)
    (le : x ≤ w.length) :
    Call I G (loop n a k) t t true (remaining n a k w x 0) := by
  obtain ⟨u,copy,mid,F⟩ := HardRowCopy.run s
  obtain ⟨v,run,after,E⟩ := suffix room (fit k w le) mid (by unfold span; omega)
    (fun l => by rw [Nat.zero_add])
  obtain ⟨r,clear,last,J⟩ := HardRowCopy.clear after
  have eq := HardRowCopy.restored s last
    (fun q a b => (J q a a).trans ((E q a b).trans (F q b b)))
  subst r
  have full := seq_run copy (seq_run run clear)
  rw [List.append_nil,List.nil_append] at full
  exact full

theorem run (room : Room n a k c w) (s : RowState c k w t 0 x 0)
    (le : x ≤ w.length) :
    Prints I G t (program n a k) (HardField.equals (N).place (D+2) x) := by
  have atom : Prints I G t (HardAtom.program n a k 1 0).farther.farther.farther
      (.atom ((N).place 0)) := by
    rw [Prints,tree,HardDeadlineWord.atom,List.append_nil]
    have home := s.bank.valid.neighbours 4 (by decide)
    exact lower s (farther home home (HardAtom.place_run s.bank.ready room I 0 (by omega)))
  have body := loop_run room s le
  rw [remaining,Nat.sub_zero,← List.range_eq_range'] at body
  rw [Prints,HardField.equals,HardFoldMachine.fields]
  exact seq_run body (choice atom (negative atom))

end ATL.Complexity.HardAddressWord
