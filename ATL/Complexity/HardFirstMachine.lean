import ATL.Complexity.HardFirstAtom

/-! From the blank work tape to the first complete atom. The first
identifier is zero and therefore tests every leading padding bit. -/
namespace ATL.Complexity.HardFirstMachine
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
open HardFirstAtom

def program (n a k : Nat) :=
  HardAtomPrint.seq (literal (introBits ++ introBits)) (HardAtom.program n a k 0 0)

def machine (n a c k : Nat) :=
  (HardHeaderMachine.writer n a c k).chain (program n a k).runOn

theorem extend {r b : Nat} {T : Transducer r 1} {R : Routine} {ys : Word}
    (h : T.FirstHalt w b) (o : T.output w b = xs) (i : (T.run w b).input = 0)
    (p : (T.run w b).head = H) (s : ClockPower.Ready c k w (T.run w b).tape)
    (l : T.space w b ≤ budget c w.length)
    (run : Call (0 : Position w) H R (T.run w b).tape (T.run w b).tape true ys) :
    let U := T.chain R.runOn
    ∃ d, U.FirstHalt w d ∧ U.output w d = xs ++ ys ∧
      (U.run w d).input = 0 ∧ (U.run w d).head = H ∧
      ClockPower.Ready c k w (U.run w d).tape ∧ U.space w d ≤ budget c w.length := by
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
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 4 w ∧
        ClockPower.Ready c k w (T.run w d).tape ∧ T.space w d ≤ budget c w.length := by
  obtain ⟨c,all⟩ := HardAtomBank.prepared n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  have atom := HardAtom.time_run s room 0 0 (by unfold span; omega)
  have run := seq_run (literal_run 0 _ _ (introBits ++ introBits)) atom
  exact ⟨room,extend h o i p s l run⟩

def cut (n a k m : Nat) :=
  let p := count n a (span k m)
  3+p+21+indexWidth p

theorem length (n a k : Nat) (w : Word) :
    (word n a k w).length = cut n a k w.length := by
  simp only [word,HardHeader.bits,HardAtom.bits,List.length_append,putHeader_length,
    putIndex_length,introBits,List.length_cons,List.length_nil,cut]
  omega

theorem space (M : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (HardWriter.target M k w).take (cut n a k w.length)) := by
  obtain ⟨c,all⟩ := prepared n a k
  refine ⟨_,1,machine n a c k,4+5*(3*c+2),fun w => ?_⟩
  obtain ⟨_,d,h,o,_,_,_,b⟩ := all w
  obtain ⟨tail,eq⟩ := HardFirstAtom.split M k w
  refine ⟨d,h,b,?_⟩
  dsimp only
  rw [eq,← length n a k w,List.take_append_of_le_length (Nat.le_refl _),List.take_length,o]

end ATL.Complexity.HardFirstMachine
