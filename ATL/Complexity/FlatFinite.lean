import ATL.Complexity.FlatFragments

/-! Explicit finite witnesses for both grammars. Enumerate profiles via the move table, then take the product with the bounded clock. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

open ATSStack
abbrev profiles (n : Nat) (w : Word) : Listing (Profile n w) where
  data := (List.finRange ((base w+base w)^n)).map
    (MoveTable.profileOfIndex (k:=base w+base w) (by unfold base; omega))
  mem j := List.mem_map.mpr ⟨MoveTable.childIndex j,List.mem_finRange _,MoveTable.profile_index _ j⟩

abbrev states (n : Nat) (w : Word) (N : Nat) : Listing (Node n w N) := by
  letI := profiles n w
  unfold Node
  infer_instance

theorem finiteWitness (R : Bool) (f : Tree k p) (l : flat R f) (a : tight R f) :
    bounded R (N:=(encodeFormula ⟨k,p,f⟩).length+2) (by omega) f := by
  let N := (encodeFormula ⟨k,p,f⟩).length+2
  have two : 2 ≤ N := by unfold N; omega
  have len : N = k+1+(p+1+(tree f).length)+2 := by
    simp [N,encodeFormula,putFormula,putHeader_length,tree,Nat.add_assoc]
  have fit : base (tree f)+base (tree f) ≤ N*N := by
    rw [← Nat.two_mul]
    exact Nat.mul_le_mul two (by unfold base; omega)
  exact (construct R two (by omega) fit
    ((criterion R f (N:=N) (by omega) (by omega) two).mpr ⟨l,a⟩)).2

end ATL.Complexity.FlatSAT.Temporal
