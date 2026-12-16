import ATL.Complexity.TreeCompile

/-! Mask materialisation is charged per strategic occurrence. The
existing binary payload is used here as a size measure only. -/
namespace ATL.Complexity.TreeCost
open Encoding PrefixImage IndexMemory
open Instructions (Op)
variable {k p B : Nat}
open PrefixBuildTrace

def atoms (os : List (Op k p)) :=
  (os.filter fun o => match o with | .atom _ => true | _ => false).length

theorem bits (os : List (Op k p)) (w : Word) :
    (os.foldr Instructions.put w).length =
      3*os.length+k*strategic os+indexWidth p*atoms os+w.length := by
  induction os with
  | nil => simp [strategic,atoms]
  | cons o os ih =>
    rw [List.foldr_cons]
    cases o <;>
      simp only [Instructions.put,List.length_cons,putIndex_length,List.length_append,
        Vector.length_toList,ih,strategic,atoms,List.filterMap_cons,mask,List.filter_cons,
        Bool.false_eq_true,if_false,if_true,Nat.mul_add,Nat.mul_one] <;> omega

theorem payload (f : InputFormula k p) :
    f.payloadBits (indexWidth p) =
      3*f.decode.nodeCount+k*strategic (Instructions.code f)+
        indexWidth p*atoms (Instructions.code f) := by
  have h := bits (Instructions.code f) []
  simpa only [Instructions.same_bits,putTree_length,Instructions.code_length,
    List.length_nil,Nat.add_zero] using h

theorem upper (f : InputFormula k p) :
    cost (Instructions.code f) ≤ 4*f.payloadBits (indexWidth p)+1 := by
  have l : strategic (Instructions.code f) ≤ f.decode.nodeCount := by
    rw [← Instructions.code_length]
    exact List.length_filterMap_le _ _
  rw [cost,Instructions.code_length,Nat.add_mul,Nat.mul_assoc 4,payload]
  omega

end ATL.Complexity.TreeCost
