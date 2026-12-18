import ATL.Complexity.HardAtomMarker

/-! Literal strings from finite control and a padded scanner that restores
the power bank. Both operations preserve the current input position. -/
namespace ATL.Complexity.HardAtomPrint
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w

def one (b : Bool) : Routine where
  n := 3
  runOn := ⟨0,fun q => q != 0,fun _ _ s => ⟨2,.stay,s,.stay,some b⟩⟩
  exit f := if f then 2 else 1
  readFlag q := q == 2
  live := rfl
  final f := by cases f <;> rfl
  decode f := by cases f <;> rfl

def seq (R S : Routine) := Control.branch R (fun ok => if ok then S else pureFlag false)

def literal : Word → Routine
  | [] => pureFlag true
  | b::bs => seq (one b) (literal bs)

variable (i : Position w)

theorem one_run (b : Bool) (h : Nat) (t : Tape) :
    Call i h (one b) t t true [b] := by
  have keep : (fun x => if x = h then t h else t x) = t := by
    funext x
    by_cases e : x = h <;> simp [e]
  refine Segment.step (o := some b) ?_ (Nat.le_refl _)
  simp [tick,one,cell,Transducer.shift,move]
  exact keep

theorem seq_run {i : Position w} {h : Nat} {R S : Routine} {v : Tape} {ys : Word}
    (l : Call i h R t u true xs) (r : Call i h S u v true ys) :
    Call i h (seq R S) t v true (xs++ys) :=
  branch (fun ok => if ok then S else pureFlag false) l r

theorem literal_run (h : Nat) (t : Tape) (bits : Word) :
    Call i h (literal bits) t t true bits := by
  induction bits with
  | nil => exact quiet (pure_exec true (Nat.le_refl _))
  | cons b bs ih => exact seq_run (one_run i b h t) ih

theorem scan {q : Nat} (v : Fin q) (s : ClockPower.Ready c k w t)
    (len : xs.length = W) (val : value xs = PaddedIndex.marked v) :
    Call i H LiveTarget.scanner (layout L xs t) t true (putIndex v []) := by
  have path := DigitScan.sweep PaddedIndex.rule L xs t
  rw [PaddedIndex.result_eq v val,DigitScan.zeros,len,← stride c 3 w,
    show layout L (List.replicate W false) t = t from (sources s).2.2.2] at path
  have first := (LiveTarget.scan_segment i path).transfer
    (chain_left PaddedIndex.scan (pureFlag true).runOn)
  have tail : Call i H (pureFlag true) t t true [] := quiet (pure_exec true (Nat.le_refl _))
  have second := Segment.transfer tail (chain_right PaddedIndex.scan (pureFlag true).runOn)
  have total := first.join second
  rw [List.append_nil] at total
  exact total

end ATL.Complexity.HardAtomPrint
