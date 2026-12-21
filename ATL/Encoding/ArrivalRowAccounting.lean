import ATL.Encoding.ArrivalRowHalt

/-! Exact decomposition including both copies, labels, cache erasure,
player reset and control transfers. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Slices Wire.Pull.Header
variable {k p : Nat}

def elapsed (u : Nat) : Nat → List (Part k p) → Nat
  | _,[] => 0
  | b,r::rs => time u b r + elapsed u (b+entries r.menus) rs

def fields (r : Part k p) := p + 2*(MenuControl.input r.menus).length + k

theorem players (d : Menus k) : k ≤ (MenuControl.input d).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [MenuControl.input_step,putHeader_length]
    have := ih (tailMenus d)
    omega

theorem fields_le (r : GameRow k p q) : fields (strip r) ≤ 3*r.size := by
  have g : p+(MenuControl.input r.menus).length ≤ r.size := by
    simp only [MenuControl.input,Block.seq_length,Block.positive,putHeader_length,
      List.length_nil,Nat.add_zero,GameRow.size]
    omega
  have t := players r.menus
  simp only [fields,strip]
  omega

theorem aggregate (x : GameInput) : ((parts x).map fields).sum ≤ 3*(encodeGame x).length := by
  have bound (ss : List (Forward.State x)) :
      (ss.map fun s => fields (strip (x.rows s))).sum ≤
      3*(ss.map fun s => (x.rows s).size).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (fields_le _) ih
  simp only [parts,List.map_map,Function.comp_def]
  apply Nat.le_trans (bound _)
  rw [encodeGame_length]
  omega

theorem split (u b : Nat) (rs : List (Part k p)) :
    elapsed u b rs = Ticket.generation rs + Ticket.elapsed u b rs + MenuControl.elapsed u b rs +
      (rs.map fields).sum + (Tape.directory u (build b) rs).written + 8*rs.length := by
  induction rs generalizing b with
  | nil => simp [elapsed,Ticket.generation,Ticket.elapsed,MenuControl.elapsed,Tape.directory]
  | cons r rs ih =>
    rw [elapsed,ih,Ticket.elapsed,MenuControl.elapsed,Tape.directory,time]
    have f : (Tape.render u (build b) r).written =
        (Tape.stream (MenuControl.items u b r)).length := rfl
    simp only [Tape.next,f,setup,fields,Ticket.generation,List.map_cons,List.sum_cons,
      Vector.length_toList,List.length_cons]
    omega

end ATL.Encoding.Listed.Forward.RowMachine
