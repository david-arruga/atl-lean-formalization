import ATL.Complexity.IndexLoop
import ATL.Complexity.QueryReader

/-! Enter from the actual query cursor. The auxiliary header remains
available at negative addresses. The final head is at the right blank. -/
namespace ATL.Complexity.IndexPass
open Encoding Block Instructions DecisionLink DecisionSeq BitTrack OpPositions

abbrev push := lift BankPush.machine
abbrev scan := follow push IndexLoop.machine
abbrev machine := follow (AlphabetLift.extend 12 AuxHeader.add) scan

def cost (n : Nat) := 2*n+5 + (2*(n+2)+3 + (n+2)*IndexLoop.step (n+2))

variable (k p : Positive) (g : Word) (f : InputFormula k.val p.val)

theorem encoded :
    let a := TokenCall.headWord k p g []
    let s := a ++ putTree f []
    ∃ t ≤ 2*s.length+3+s.length*IndexLoop.step s.length,
      Call scan a.length (tape clear (Machine.initialTape s)) t true s.length
        (tape (marks clear (starts a.length (code f))) (Machine.initialTape s)) := by
  let a := TokenCall.headWord k p g []
  have e : bits (code f) = putTree f [] := same_bits ..
  have forest : TreeScan.Forest k.val p.val (0+1) (bits (code f)) := by
    rw [e]
    exact .cons f .nil
  obtain ⟨t,le,h⟩ := IndexLoop.loop k p (code f) g 0 clear forest (Nat.zero_le _)
  rw [e] at le h
  have x := BankPush.push 0 a (putTree f [])
  rw [BankStart.empty] at x
  have limit : ∀ ops : List (Op k.val p.val), ops.length ≤ (bits ops).length := by
    intro ops
    induction ops with
    | nil => exact Nat.zero_le _
    | cons o os ih =>
      rw [List.length_cons,show bits (o :: os) = put o (bits os) from rfl,
        OpPositions.append,List.length_append]
      have := width o
      omega
  have l := limit (code f)
  rw [e] at l
  have size : (code f).length ≤ (a ++ putTree f []).length := by rw [List.length_append]; omega
  exact ⟨_,Nat.add_le_add (by simp only [List.length_append,a]; omega)
    (Nat.le_trans le (Nat.mul_le_mul_right _ size)),pass (BitTrack.call clear x) h⟩

def output (u : Word) (f : InputFormula k.val p.val) : Tape 21 := fun i =>
  tape (marks clear (starts (2+u.length) (code f)))
    (Machine.initialTape (AuxHeader.aux ++ (u ++ putTree f []))) (i+2)

theorem enter :
    let u := QueryReader.lead k p g
    let s := u ++ putTree f []
    ∃ t ≤ cost s.length,
      Call machine u.length (Machine.initialTape s) t true s.length (output k p u f) := by
  let u := QueryReader.lead k p g
  let s := u ++ putTree f []
  obtain ⟨t,le,⟨c,x,last⟩⟩ := encoded k p g f
  rw [QueryReader.augmented,List.append_assoc] at x le
  have y := TapeShift.translate 2 x
  simp only [TapeShift.shift] at y
  have a : (AuxHeader.aux ++ u).length = 2+u.length := List.length_append
  have b : (AuxHeader.aux ++ s).length = 2+s.length := List.length_append
  rw [a,b,show ((2+u.length : Nat) : Int)-2 = u.length by omega,
    show ((2+s.length : Nat) : Int)-2 = s.length by omega] at y
  have z := AlphabetLift.call 12 (AuxHeader.enter u (putTree f []))
  rw [AlphabetLift.initial] at z
  have q : Call scan u.length (AlphabetLift.up 12 (fun i =>
      Machine.initialTape (a := 9) (AuxHeader.aux ++ s) (i+2))) t true s.length
      (output k p u f) := ⟨c,y,last⟩
  rw [b,Nat.add_comm 2 s.length] at le
  exact ⟨_,Nat.add_le_add (by change 2*u.length+5 ≤ 2*s.length+5
                              simp [s]; omega) le,pass z q⟩

end ATL.Complexity.IndexPass
