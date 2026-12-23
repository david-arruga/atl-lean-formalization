import ATL.Encoding.ArrivalCommonLinearWriter

/-! The second pass reads every menu, even if the first player has
already supplied the common proposal. The lower bound charges only
this pass and the preamble. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
variable {k p u : Nat}

theorem proposal_read (xs : List (Fin u)) :
    (proposal xs).length ≤ proposalCost (indexWidth u) xs.length := by
  rw [proposal,Wire.proposal_length,proposalCost,Nat.mul_add xs.length,
    Nat.mul_add xs.length,← Nat.mul_assoc,Nat.mul_comm xs.length 2,Nat.mul_assoc]
  omega

theorem body_read (m : List (List (Fin u))) :
    (body m).length ≤ bodyCost (indexWidth u) m := by
  induction m with
  | nil => simp [body]
  | cons x m ih =>
    have := proposal_read x
    rw [show body (x::m) = proposal x ++ body m by rfl,List.length_append,
      bodyCost,List.map_cons,List.sum_cons,Nat.add_assoc,← bodyCost]
    omega

theorem slots_read (r : Row k p u) (is : List (Fin k)) :
    (menus r is).length ≤ slotCost r is := by
  induction is with
  | nil => simp [menus]
  | cons i is ih =>
    have := body_read (r.moves i)
    rw [show menus r (i::is) = menu (r.moves i) ++ menus r is by rfl,
      List.length_append,menu_length,slotCost,List.map_cons,List.sum_cons,Nat.add_assoc _ _ 1,
      ← slotCost,menuCost]
    omega

theorem row_read (r : Row k p u) : (ordinary r).length ≤ rowTime r := by
  have := slots_read r (List.finRange k)
  simp only [ordinary,List.length_append,Vector.length_toList,rowTime,slotTime,labelCost]
  omega

end ATL.Encoding.Listed.Forward.Common.Scanner

namespace ATL.Encoding.Listed.Forward.Common.Writer

theorem many_read {k p u : Nat} (rs : List (Row k p u)) :
    (rs.flatMap Scanner.ordinary).length ≤ many rs := by
  induction rs with
  | nil => simp
  | cons x xs ih =>
    have := Scanner.row_read x
    rw [List.flatMap_cons,List.length_append,many,List.map_cons,List.sum_cons,
      Nat.add_assoc,← many,perRow]
    omega

theorem read_bound (d : Bare.Table) : 2 * (Bare.encode d).length ≤ ticks d := by
  have a := many_read (RowPass.tableRows d)
  have e : (preamble d).length ≤ setup d.players.val d.atoms.val d.states.val d.keys.val := by
    simp only [preamble,headers,hdr,List.length_append,Shared.ref_length,Field.dest,
      Block.index,putHeader_length,putIndex_length,List.length_nil,setup,headCost,refCost,
      Nat.mul_add,Nat.mul_one]
    omega
  rw [ticks,cost,input,List.length_append]
  omega

theorem tight (g : Bare.Game) :
    let d := Bare.table g
    2 * (Bare.encode d).length ≤ ticks d ∧ ticks d ≤ 72 * (Bare.encode d).length :=
  ⟨read_bound _,linear g⟩

end ATL.Encoding.Listed.Forward.Common.Writer
