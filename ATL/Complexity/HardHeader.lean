import ATL.Complexity.HardDouble

/-! The fixed prefix contains the player header and the constant part of
the atom count. The variable unary suffix consumes the accumulator. -/
namespace ATL.Complexity.HardHeader
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream
variable {c k n a : Nat} {w : Word} {t : Tape}
open HardAccumulator
open HardDouble

def fixed (n a : Nat) := putHeader 1 (List.replicate (5+cellCount n a) true)
def bits (n a k m : Nat) := putHeader 1 (putHeader (HardNames.count n a (span k m)) [])

theorem ones (l j : Nat) :
    List.replicate l true ++ putHeader j [] = putHeader (l+j) [] := by
  induction l with
  | zero => simp
  | succ l ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,putHeader]

theorem split (n a k m : Nat) :
    fixed n a ++ putHeader (2*span k m) [] = bits n a k m := by
  rw [fixed,← putHeader_append,ones,bits]
  rw [show 5+cellCount n a+2*span k m = HardNames.count n a (span k m) by
    unfold HardNames.count; omega]

theorem target (M : Machine n a) (k : Nat) (w : Word) :
    HardWriter.target M k w = bits n a k w.length ++
      putTree (HardWord.input M w ((w.length+2)^k)).tree [] := by
  rw [bits,← putHeader_append,← putHeader_append,List.nil_append]
  rfl

def finish {s : Nat} (T : Transducer s 1) (n a : Nat) :=
  (T.chain (FixedOutput.machine 1 (fixed n a))).chain (UnaryOutput.machine 1)

theorem restore {s : Nat} {T : Transducer s 1} (n a : Nat)
    (ready : ClockPower.Ready c k w t)
    (stage : Stage T c w t (budget c w.length) (2*span k w.length)) :
    let N := finish T n a
    ∃ d, N.FirstHalt w d ∧ N.output w d = bits n a k w.length ∧
      (N.run w d).input = 0 ∧ (N.run w d).head = offset c 4 w ∧
      (N.run w d).tape = t ∧ N.space w d ≤ budget c w.length := by
  obtain ⟨b,h,i,p,o,l,valid,frame,xs,len,stored,val⟩ := stage.done
  obtain ⟨halt,out,peak,last⟩ := FixedOutput.chain_word (fixed n a) h
  rw [o,List.nil_append] at out
  have clear : RegisterLoop.cleared c 3 w (T.run w b).tape = t :=
    ClaimAddress.restore (sources ready).2.2.2
      (stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)) frame
      (UnaryOutput.clear_frame stored len)
  obtain ⟨d,_,done,pos,home,tape,word,space⟩ :=
    UnaryOutput.header_run halt (c := c) (h := 4) (by rw [last]; exact p)
      (by decide : 3 < 4) (by decide : 4 < 5) (by rw [last]; exact valid)
      len (by rw [last]; exact stored)
  rw [last] at pos tape
  rw [out,val,split] at word
  exact ⟨d,done,word,pos.trans i,home,tape.trans clear,Nat.le_trans (Nat.le_of_eq (space.trans peak)) l⟩

end ATL.Complexity.HardHeader
