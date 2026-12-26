import ATL.Complexity.ATSClauseEmitRow

/-! MC-011. Only the root needs to inspect all pattern locations
for every proposal. Every subsequent row has a known destination. -/
namespace ATL.Complexity.ATSClauses.Emit
open Encoding
variable {m n : Nat} (x : Instance m n)

def tableBits := sweep (writeRow x) (points n)

theorem table_out :
    (tableBits x).out =
      (Listed.Wire.rows (numbered x).players (numbered x).atoms
        (numbered x).states).bits (numbered x).rows := by
  simp only [tableBits,sweep_out,points_order,List.flatMap_map,writeRow_out]
  rfl

theorem table_bound :
    (tableBits x).cost ≤ 4*((m+n+1)*(8*n+1)*rate n) + 8*(8*n+1)+1 := by
  let root : Point n := (encode none,none)
  let rest := ((List.finRange n).flatMap (fun j => patterns.map fun b => some (j,b))).map
    (fun s => (encode s,s))
  have layout : points n = root :: rest := by
    rw [points_data]
    rfl
  have len : rest.length+1 = 8*n+1 := by
    have := points_length n
    rw [layout,List.length_cons] at this
    exact this
  have loop (p : Point n) (hp : p ∈ rest) :
      (writeRow x p).cost ≤ (m+n+1)*rate n := by
    have visits_one : visits p = 1 := by
      obtain ⟨s,t,rfl⟩ := List.mem_map.mp hp
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp t
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
      rfl
    simpa only [visits_one,Nat.one_mul] using writeRow_bound x p
  have r : visits root = 8*n+1 := rfl
  have b := writeRow_bound x root
  rw [r,← Nat.mul_assoc] at b
  have l := sweep_bound _ _ loop
  have e := join_bound _ _ b l
  rw [tableBits,layout]
  change 6+(join (writeRow x root) (sweep (writeRow x) rest)).cost ≤ _
  apply Nat.le_trans (Nat.add_le_add_left e 6)
  have f : (m+n+1)*(8*n+1)*rate n = (rest.length+1)*((m+n+1)*rate n) := by
    rw [len,Nat.mul_comm (m+n+1) (8*n+1),Nat.mul_assoc]
  rw [f,Nat.succ_mul rest.length, Nat.mul_add rest.length,← Nat.mul_assoc rest.length 2,
    Nat.mul_comm rest.length 2,Nat.mul_assoc 2]
  omega

end ATL.Complexity.ATSClauses.Emit
