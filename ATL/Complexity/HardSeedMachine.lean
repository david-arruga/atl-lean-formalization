import ATL.Complexity.HardRowStart

/-! Reach the positive-time clause with all three loop registers empty. -/
namespace ATL.Complexity.HardSeedMachine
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
local notation "Z" => RowState c k w t 0 0 0

def word (M : Machine n a) (k : Nat) (w : Word) :=
  let d := span k w.length
  HardGuard.word M k w ++ (tree (HardSeed.seed M (names n a d) d w) ++ HardDeadline.negBits)

theorem split (M : Machine n a) (k : Nat) (w : Word) :
    let d := span k w.length
    HardWriter.target M k w = word M k w ++ tree (HardGuard.rest M (names n a d) d) := by
  intro d
  rw [HardGuard.split]
  simp only [word,d,List.append_assoc]

def program (M : Machine n a) (k : Nat) :=
  HardAtomPrint.seq (HardSeedPrint.program M k) (literal HardDeadline.negBits)

def machine (M : Machine n a) (c k : Nat) :=
  (HardRowStart.grow (HardGuardMachine.machine M c k)).chain (program M k).runOn

theorem append {r b : Nat} {T : Transducer r 1} {R : Routine} {ys : Word}
    (h : T.FirstHalt w b) (o : T.output w b = xs) (i : (T.run w b).input = 0)
    (p : (T.run w b).head = G) (s : RowState c k w (T.run w b).tape 0 0 0)
    (l : T.space w b ≤ offset c 8 w)
    (run : Call I G R (T.run w b).tape (T.run w b).tape true ys) :
    let U := T.chain R.runOn
    ∃ d, U.FirstHalt w d ∧ U.output w d = xs ++ ys ∧
      (U.run w d).input = 0 ∧ (U.run w d).head = G ∧
      RowState c k w (U.run w d).tape 0 0 0 ∧ U.space w d ≤ offset c 8 w := by
  obtain ⟨d,halt,eq,out,space⟩ := chain_run run h i p rfl
  rw [o] at out
  refine ⟨d,halt,out,?_,?_,?_,Nat.le_trans (Nat.le_of_eq space) l⟩
  all_goals rw [eq]
  · rfl
  · rfl
  · exact s

theorem prepared (M : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine M c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = word M k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 7 w ∧
        RowState c k w (T.run w d).tape 0 0 0 ∧ T.space w d ≤ offset c 8 w := by
  obtain ⟨c,all⟩ := HardGuardMachine.prepared M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  obtain ⟨_,first,out,pos,home,ready,bound⟩ := HardRowStart.allocate h o i p s l
  exact ⟨room,append first out pos home ready bound
    (seq_run (HardSeedPrint.run room ready M) (literal_run 0 _ _ HardDeadline.negBits))⟩

end ATL.Complexity.HardSeedMachine
