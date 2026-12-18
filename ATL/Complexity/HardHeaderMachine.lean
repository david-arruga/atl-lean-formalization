import ATL.Complexity.HardHeader

/-! A logarithmic-space transducer for both headers. The returned power
bank is ready for subsequent routines at the original home marker. -/
namespace ATL.Complexity.HardHeaderMachine
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream
variable {c k n a : Nat} {w : Word} {t : Tape}
open HardHeader HardDouble

def writer (n a c k : Nat) := finish (machine c k) n a

theorem prepared (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := writer n a c k
      2*span k w.length < 2^widthAt c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = bits n a k w.length ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 4 w ∧
        ClockPower.Ready c k w (T.run w d).tape ∧ T.space w d ≤ budget c w.length := by
  obtain ⟨c,all⟩ := ClockPower.stream_power 1 0 k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,init⟩ := all w
  have fit := Nat.lt_of_le_of_lt (capacity w.length k) cap
  obtain ⟨t,ready,stage⟩ := load init fit
  obtain ⟨d,h,o,i,p,eq,b⟩ := restore n a ready stage
  exact ⟨fit,d,h,o,i,p,eq.symm ▸ ready,b⟩

theorem space (n a k : Nat) : LogSpaceMap (fun w => bits n a k w.length) := by
  obtain ⟨c,all⟩ := prepared n a k
  refine ⟨_,1,writer n a c k,4+5*(3*c+2),fun w => ?_⟩
  obtain ⟨_,d,h,o,_,_,_,b⟩ := all w
  exact ⟨d,h,b,o⟩

theorem timed (n a k : Nat) : HardWriter.Timed (fun w => bits n a k w.length) :=
  HardWriter.ofSpace (space n a k)

theorem initialSegment (M : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (HardWriter.target M k w).take
      (3+HardNames.count n a (span k w.length))) := by
  have eq (w : Word) : (HardWriter.target M k w).take
      (3+HardNames.count n a (span k w.length)) = bits n a k w.length := by
    have l : 3+HardNames.count n a (span k w.length) = (bits n a k w.length).length := by
      simp only [bits,putHeader_length,List.length_nil]
      omega
    rw [HardHeader.target,l,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  simpa only [eq] using (show LogSpaceMap (fun w => bits n a k w.length) from space n a k)

end ATL.Complexity.HardHeaderMachine
