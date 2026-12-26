import ATL.Complexity.ATSClauseEmitTable

/-! MC-011. Direct writer for a numbered three-literal instance.
The inputs here are the small dimensions and indexed literal data.
The procedure prints labels, all proposal directories and a next
formula. It does not construct or traverse the joint profiles. -/
namespace ATL.Complexity.ATSClauses.Emit
open Encoding
variable {m n : Nat} (x : Instance m n)

def start (n : Nat) : Tape :=
  ⟨putIndex (⟨0,by omega⟩ : Fin (8*n+1)) [], 6*indexWidth (8*n+1)+4, by
    rw [putIndex_length,List.length_nil]
    omega⟩

theorem start_out (n : Nat) :
    (start n).out = (Listed.Field.dest (states n).length).bits (encode none) :=
  dest_out (n := n) (encode none)

/-- Two fixed three-bit tags, the coalition mask and the sole atom.
Charge for generating the player list, writing the mask and copying
the mask into the final query. -/
def query (m : Nat) : Tape :=
  ⟨false :: true :: true :: ((players m).map Option.isSome ++ [false,false,false,false]),
    6*(m+1)+16, by
      simp only [List.length_cons,List.length_append,List.length_map,players_length,List.length_nil]
      omega⟩

theorem mask_list (m : Nat) : (mask m).toList = (players m).map Option.isSome := by
  apply List.ext_getElem
  · simp
  · intro i h hi
    simp [mask,name]

theorem query_out :
    (query m).out = putTree (numbered x).formula [] := by
  change _ = putTree (InputFormula.next (mask m) (.atom (0 : Fin 1))) []
  rw [putTree,putTree,mask_list]
  rfl

def write : Tape :=
  join (unary (m+1)) (join (unary 1) (join (unary (8*n+1))
    (join (start n) (join (tableBits x) (query m)))))

theorem write_eq : (write x).out = Listed.Wire.encode (numbered x) := by
  have k : (unary (m+1)).out = Listed.Field.positive.bits (numbered x).players := by
    change putHeader _ [] = putHeader (players m).length []
    rw [players_length]
  have q : (unary (8*n+1)).out = Listed.Field.positive.bits (numbered x).states := by
    change putHeader _ [] = putHeader (states n).length []
    rw [states_length]
  simp only [write,join,k,q,query_out x,start_out,table_out]
  simp only [Listed.Wire.encode,Listed.Wire.frame,Listed.Wire.prefixOf,List.append_assoc]
  rfl

theorem write_charge :
    (write x).cost ≤ 8*((m+n+1)*(8*n+1)*rate n) + 6*m + 6*(m+1) +
      22*(8*n+1) + 12*indexWidth (8*n+1) + 100 := by
  have t := join_bound _ (query m) (table_bound x) (Nat.le_refl _)
  have a := join_bound (start n) _ (Nat.le_refl _) t
  have b := join_bound (unary (8*n+1)) _ (Nat.le_refl _) a
  have c := join_bound (unary 1) _ (Nat.le_refl _) b
  apply Nat.le_trans (join_bound (unary (m+1)) _ (Nat.le_refl _) c)
  dsimp only [unary,start,query]
  omega

theorem width_bound (n : Nat) : indexWidth (8*n+1) ≤ n+3 := by
  apply (indexWidth_le_iff ..).mpr
  refine ⟨by omega,?_⟩
  rw [Nat.pow_add]
  have h := Nat.lt_two_pow_self (n := n)
  omega

/-- A cubic polynomial after bounding the width by n+3.
The sharper bound in write_charge uses the binary width itself. -/
theorem write_bound : (write x).cost ≤ 65536 * (m+n+1)^3 := by
  have pos := x.positive
  have width := width_bound n
  have q : 8*n+1 ≤ 8*(m+n+1) := by omega
  have rate' : rate n ≤ 704*(m+n+1) := by unfold rate; omega
  have big : (m+n+1)*(8*n+1)*rate n ≤ (8*704)*(m+n+1)^3 := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ q) rate') ?_
    apply Nat.le_of_eq
    rw [Nat.pow_succ,Nat.pow_two]
    ac_rfl
  have base : m+n+1 ≤ (m+n+1)^3 := Nat.le_self_pow (by decide) _
  apply Nat.le_trans (write_charge x)
  omega

end ATL.Complexity.ATSClauses.Emit
