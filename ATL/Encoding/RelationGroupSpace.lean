import ATL.Encoding.RelationGroupClock

/-! The representation size depends on the replies *with multiplicity*.
Bound it independently of the clock used to discover them. -/
namespace ATL.Encoding.Listed.Relation.VM.Rows
open Forward Group RelationCheck

variable {k p q : Nat}

theorem values_le (xs : List (Fin q)) :
    (Gather.values (xs.map Fin.val)).length ≤ (q+1)*xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    rw [List.length_cons,Nat.mul_succ]
    simp only [Gather.values,List.map_cons,List.flatMap_cons,Gather.answer,List.length_append,
      List.length_cons,putHeader_length,List.length_nil] at ih ⊢
    omega

theorem record_le (xs : List (List (Fin q))) :
    (record xs).length ≤ (q+1)*RelationCheck.mass xs+2*xs.length+1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have g := values_le x
    have e : record (x::xs) = Gather.block (x.map Fin.val) ++ record xs := by
      simp only [record,Gather.encoded,List.map_cons,List.flatMap_cons,List.append_assoc]
    rw [e,List.length_append,Gather.block,List.length_cons,List.length_append,
      List.length_cons,List.length_nil,List.length_cons,
      show RelationCheck.mass (x::xs) = x.length+RelationCheck.mass xs by simp [RelationCheck.mass],Nat.mul_add]
    omega

theorem space (x : Bare.Game) (a : Fin x.players.val → Bool) (N : Nat)
    (h : (Bare.bits x).length ≤ N) : (bits (mask a) x).length ≤ (N+3)*N := by
  let G : FiniteCGS x.players.val x.states.val x.atoms.val := (Bare.attach x).game
  let w := fun s => record (proposals G a s)
  have f (s : Fin x.states.val) : (w s).length ≤ (N+3)*((x.rows s).size+1) := by
    have b := record_le (proposals G a s)
    rw [proposal_mass,show FiniteCGS.actionProduct (G.moveCount s) = entries (x.rows s).menus
      from GameBounds.product_eq _] at b
    have u : (proposals G a s).length ≤ entries (x.rows s).menus := by
      rw [proposals,List.length_map,G.side_length]
      have g := Nat.le_mul_of_pos_right (G.sideProfiles a s).length
        (sidePos G (fun i => !(a i)) s)
      rw [G.side_length,G.side_length,FiniteCGS.product_split] at g
      exact Nat.le_trans g (Nat.le_of_eq (GameBounds.product_eq _))
    have e := GameBounds.row_le (x.rows s)
    have g := Streams.split x
    have t := Nat.mul_le_mul (show x.states.val ≤ N by omega) e
    rw [Nat.add_mul] at b
    rw [Nat.mul_succ,Nat.add_mul]
    unfold w
    omega
  have g (ss : List (Fin x.states.val)) :
      (ss.flatMap w).length ≤ (N+3)*(((ss.map x.rows).flatMap GameRow.bits).length+ss.length) := by
    induction ss with
    | nil => exact Nat.zero_le _
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.flatMap_cons,List.length_append,
        GameRow.bits_length,List.length_cons,
        show (x.rows s).size+((ss.map x.rows).flatMap GameRow.bits).length+(ss.length+1) =
          (x.rows s).size+1+(((ss.map x.rows).flatMap GameRow.bits).length+ss.length) by omega,
        Nat.mul_add]
      exact Nat.add_le_add (f _) ih
  have e := Streams.split x
  unfold Streams.rows at e
  rw [proposals_eq]
  exact Nat.le_trans (g _) (Nat.mul_le_mul_left _ (by rw [List.length_finRange]; omega))

end ATL.Encoding.Listed.Relation.VM.Rows
