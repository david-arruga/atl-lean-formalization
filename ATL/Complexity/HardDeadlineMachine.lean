import ATL.Complexity.HardPayloadStart

/-! First halt after both headers, the entire deadline test and the
negation introducing the second operand of the root conjunction. -/
namespace ATL.Complexity.HardDeadlineMachine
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
open HardDeadlineWord

def program (n a k : Nat) :=
  HardAtomPrint.seq (literal lead)
    (HardAtomPrint.seq (HardDeadline.program n a k) (literal HardDeadline.negBits))

def machine (n a c k : Nat) :=
  (HardPayloadStart.machine n a c k).chain (program n a k).runOn

theorem append {r b : Nat} {T : Transducer r 1} {R : Routine} {ys : Word}
    (h : T.FirstHalt w b) (o : T.output w b = xs) (i : (T.run w b).input = 0)
    (p : (T.run w b).head = A) (s : Bank c k w (T.run w b).tape 0)
    (l : T.space w b ≤ offset c 6 w)
    (run : Call (0 : Position w) A R (T.run w b).tape (T.run w b).tape true ys) :
    let U := T.chain R.runOn
    ∃ d, U.FirstHalt w d ∧ U.output w d = xs ++ ys ∧
      (U.run w d).input = 0 ∧ (U.run w d).head = A ∧
      Bank c k w (U.run w d).tape 0 ∧ U.space w d ≤ offset c 6 w := by
  obtain ⟨d,halt,eq,out,space⟩ := chain_run run h i p rfl
  rw [o] at out
  refine ⟨d,halt,out,?_,?_,?_,Nat.le_trans (Nat.le_of_eq space) l⟩
  all_goals rw [eq]
  · rfl
  · rfl
  · exact s

theorem prepared (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine n a c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = word n a k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 5 w ∧
        Bank c k w (T.run w d).tape 0 ∧ T.space w d ≤ offset c 6 w := by
  obtain ⟨c,all⟩ := HardPayloadStart.prepared n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  have run := seq_run (literal_run 0 _ _ lead) (seq_run (HardDeadline.run room 0 s)
    (literal_run 0 _ _ HardDeadline.negBits))
  rw [← List.append_assoc] at run
  exact ⟨room,append h o i p s l run⟩

theorem space (n a k : Nat) : LogSpaceMap (word n a k) := by
  obtain ⟨c,all⟩ := prepared n a k
  refine ⟨_,1,machine n a c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,d,h,o,_,_,_,b⟩ := all w
  exact ⟨d,h,Nat.le_trans b (RootComplete.space_bound c w),o⟩

theorem timed (n a k : Nat) : HardWriter.Timed (word n a k) :=
  HardWriter.ofSpace (space n a k)

end ATL.Complexity.HardDeadlineMachine
