import ATL.Complexity.FreshReset

/-! Enter the stream at the first tag, then return a standard binary
input to the supplied-signature decider. -/
namespace ATL.Complexity.FreshPayload
open Encoding Block DecisionLink DecisionSeq SATPrefix SATHeaders FreshBranch FreshCode
open OpPositions ValidTag

abbrev machine := follow (AlphabetLift.extend 1 FreshLoop.machine) FreshReset.machine
def cost (n : Nat) := (n+1)*FreshStep.step (2*n+6) + (2*n+1+6)

def Post (w : Word) (ok : Bool) (j : Int) (s : Tape 9) :=
  if ok then ∃ v : Word, j = 0 ∧ s = Machine.initialTape v ∧
    v.length ≤ 2*w.length+1 ∧ generalSAT w = suppliedSAT v
  else generalSAT w = false

theorem front_eq (k : Nat) (p : Positive) :
    front k p [] = true :: false :: prefixBits (count k) p := by
  simp only [front,FieldGap.headers,GameHeaders.bits,List.append_nil]
  rfl

theorem data (k : Nat) (p : Positive) (w : Word) :
    prefixBits (count k) p ++ w = field (k+1) p.val w := by
  simp [prefixBits,positive,count,field,← putHeader_append]

theorem run (k : Nat) (p : Positive) (w : Word) :
    let src := field k p.val w
    let a := prefixBits (count k) p
    ∃ t ≤ cost src.length, ∃ ok j s,
      Call machine a.length (padded (true :: src)) t ok j s ∧ Post src ok j s := by
  intro src a
  have large : w.length ≤ src.length := by simp only [src,field,putHeader_length]; omega
  have len : (a ++ w).length = src.length+1 := by rw [data]; rfl
  have room : (front k p [] ++ w).length + w.length ≤ 2*src.length+6 := by
    rw [front_eq,List.cons_append,List.cons_append,List.length_cons,List.length_cons]
    change (a ++ w).length + 1 + 1 + w.length ≤ _
    omega
  obtain ⟨t,le,ok,l,v,c,h⟩ :=
    FreshLoop.scan k p (2*src.length+6) (src.length+1) [] w room (by omega)
  rw [front_eq,List.cons_append,List.cons_append,data] at c
  have lifted := AlphabetLift.call 1 c
  rw [AlphabetLift.initial] at lifted
  have q := FreshReset.shift lifted
  rw [List.length_cons,List.length_cons,show ((a.length+1+1 : Nat) : Int)-2 = a.length by omega] at q
  unfold cost
  cases ok with
  | false => exact ⟨_,Nat.le_trans le (Nat.le_add_right ..),false,_,_,fail _ q,FreshSyntax.bad h⟩
  | true =>
    obtain ⟨os,rfl,rfl,rfl⟩ := h
    let out := field (k+1) p.val (bits (os.map wide))
    have cap : out.length ≤ 2*src.length+1 := by
      have := FreshSyntax.length os
      simp only [out,src,field,putHeader_length]
      omega
    rw [front_eq,List.cons_append,List.cons_append,data,AlphabetLift.initial,
      List.length_cons,List.length_cons,show ((out.length+1+1 : Nat) : Int)-2 = out.length by omega] at q
    exact ⟨_,Nat.add_le_add le (Nat.add_le_add_right cap 6),true,_,_,pass q (FreshReset.reset out),
      out,rfl,rfl,cap,FreshSyntax.transfer os⟩

end ATL.Complexity.FreshPayload
