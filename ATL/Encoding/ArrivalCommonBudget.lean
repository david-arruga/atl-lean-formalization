import ATL.Encoding.ArrivalCommonWire

/-! Compact costs on the original input bits. Both layers of indirection
are charged. None of the estimates requires a player to vary anywhere. -/
namespace ATL.Encoding.Listed.Forward.Common
open Wire.Pull.Project.Expand

variable (x : GameInput) (s : State x)

abbrev width := indexWidth (x.states.val + x.game.transitionCount)

theorem active_le : active x s ≤ width x := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact Nat.le_trans (Active.product _) (Nat.le_trans (GameBounds.local_entries x s)
    (Nat.le_trans (Nat.le_add_left _ _) (indexWidth_fits _)))

theorem stored_le : stored (entry x s) ≤ (width x + 1) * degree x s := by
  rw [stored_count,Nat.succ_mul]
  have := Nat.mul_le_mul_right (degree x s) (active_le x s)
  split <;> omega

theorem inline_le : inlineCount (entry x s) ≤ stored (entry x s) := by
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply GameBounds.sum_mono
  intro a
  rw [entry,slot]
  split
  · exact Nat.zero_le _
  · rw [arity_eq,menu_mass,FiniteCGS.length_jointProfiles]
    have le : x.game.moveCount s a ≤ entries (x.rows s).menus := by
      have aux {k : Nat} (d : Menus k) (i : Fin k) : (d i).val ≤ entries d := by
        induction k with
        | zero => exact Fin.elim0 i
        | succ k ih =>
          rw [entries]
          cases i using Fin.cases with
          | zero => exact Nat.le_mul_of_pos_left _ (entries_pos _)
          | succ b =>
            exact Nat.le_trans (ih (tailMenus d) b) (Nat.le_mul_of_pos_right _ (d 0).property)
      exact aux _ _
    exact Nat.le_trans le (Nat.le_of_eq (GameBounds.product_eq _).symm)

variable (g : Bare.Game)
abbrev compact := compress (Bare.table g)
abbrev N := (Bare.bits g).length

theorem fit : g.players.val + g.atoms.val + g.states.val +
    (Bare.attach g).game.transitionCount ≤ N g := by
  have t := Bare.size (Bare.attach g)
  rw [Bare.inputBits] at t
  exact t

theorem references :
    localRefs (compact g) + Active.total (Bare.attach g) = g.states.val*g.players.val := by
  let y := Bare.attach g
  have aux (l : List (State y)) :
      (l.map fun i => refs (entry y i)).sum + (l.map (active y)).sum =
        l.length * y.players.val := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := reference_count y i
      omega
  have h := aux (List.finRange _)
  rw [List.length_finRange] at h
  exact h

theorem reference_budget :
    localRefs (compact g) ≤ N g ∧ (compact g).states.val ≤ N g := by
  have t := Full.dense (Bare.attach g)
  rw [Bare.inputBits,Nat.mul_comm] at t
  have h : g.states.val*g.players.val ≤ N g := t
  have := references g
  have := fit g
  have st : (compact g).states.val = g.states.val+(Bare.attach g).game.transitionCount :=
    states (Bare.attach g)
  constructor <;> omega

theorem membership_budget :
    memberships (compact g) ≤ (width (Bare.attach g)+1)*(Bare.attach g).game.transitionCount := by
  let y := Bare.attach g
  have aux (l : List (State y)) :
      (l.map fun i => stored (entry y i)).sum ≤ (width y+1)*(l.map (degree y)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (stored_le y i) ih
  rw [GameBounds.count_eq]
  exact aux (List.finRange _)

theorem proposal_budget : proposals (compact g) ≤ memberships (compact g) :=
  GameBounds.sum_mono (List.finRange (Bare.attach g).states.val) _ _ (inline_le (Bare.attach g))

theorem label_budget : g.states.val*g.atoms.val ≤ N g := by
  let y := Bare.attach g
  have le (i : State y) : y.atoms.val ≤ (y.rows i).size := by
    unfold GameRow.size
    omega
  have b := GameBounds.sum_mono (List.finRange y.states.val) _ _ le
  rw [List.map_const',List.sum_replicate_nat,List.length_finRange] at b
  have l := congrArg List.length (Bare.input y)
  rw [Bare.inputBits,List.length_append,encodeGame_length,putTree_length,List.length_nil] at l
  change y.states.val*y.atoms.val ≤ (Bare.bits (Bare.projectGame y)).length
  omega

theorem key_budget :
    (compact g).states.val * indexWidth (compact g).keys.val ≤ N g * width (Bare.attach g) :=
  Nat.mul_le_mul (reference_budget g).2 (Preamble.mono _ _ (Nat.le_add_right ..))

theorem bit_budget :
    let w := width (Bare.attach g)
    (encode (compact g)).length ≤ (10 + w + (w+1)*(w+3))*N g := by
  intro w
  have size := fit g
  have st : (compact g).states.val = g.states.val+(Bare.attach g).game.transitionCount :=
    states (Bare.attach g)
  have sw : indexWidth (compact g).states.val = w := congrArg indexWidth st
  have low := g.states.property
  have wp : w ≤ N g := by
    have := Nat.log2_le_self (g.states.val+(Bare.attach g).game.transitionCount-1)
    change indexWidth (g.states.val+(Bare.attach g).game.transitionCount) ≤ _
    unfold indexWidth
    omega
  have row := Full.dense (Bare.attach g)
  rw [Bare.inputBits,Nat.mul_comm] at row
  have row' : g.states.val*g.players.val ≤ N g := row
  have l := label_budget g
  have r : g.states.val*(g.atoms.val+1+g.players.val) ≤ 3*N g := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega
  have key := key_budget g
  change _ ≤ N g*w at key
  rw [Nat.mul_comm (N g)] at key
  have m : memberships (compact g) ≤ (w+1)*N g :=
    Nat.le_trans (membership_budget g) (Nat.mul_le_mul_left _ (by omega))
  have charge := Nat.mul_le_mul_right (w+3) m
  rw [Nat.mul_right_comm (w+1),Nat.mul_add (memberships _)] at charge
  have p := proposal_budget g
  rw [length,sw]
  change g.players.val+g.atoms.val+(compact g).states.val+g.states.val+4+w+
    (compact g).states.val*indexWidth (compact g).keys.val+
    g.states.val*(g.atoms.val+1+g.players.val)+2*proposals (compact g)+
    memberships (compact g)*(1+w) ≤ _
  rw [Nat.mul_add (memberships _),Nat.mul_one,Nat.add_mul,Nat.add_mul]
  omega

theorem quadratic : (encode (compact g)).length ≤ 19*(N g)^2 + 13*N g := by
  let w := width (Bare.attach g)
  have sz := fit g
  have pos := g.states.property
  have a : w^3 ≤ 8*N g :=
    Nat.le_trans (Active.digits (g.states.val+(Bare.attach g).game.transitionCount) (by omega))
      (Nat.mul_le_mul_left _ (by omega))
  have b : 0 < w := indexWidth_pos _
  have c : w^2 ≤ w^3 := by rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ b
  have small : w ≤ N g := by
    have := Nat.log2_le_self (g.states.val+(Bare.attach g).game.transitionCount-1)
    change indexWidth (g.states.val+(Bare.attach g).game.transitionCount) ≤ _
    unfold indexWidth
    omega
  have h : 10+w+(w+1)*(w+3) ≤ 19*N g+13 := by
    rw [Nat.succ_mul,Nat.mul_add,← Nat.pow_two]
    omega
  apply Nat.le_trans (bit_budget g)
  rw [Nat.pow_two,← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ h

theorem literal_memberships :
    (Bare.expand (Bare.table g)).memberships = (Bare.attach g).game.membershipCount ∧
    (Bare.attach g).game.sharedCount ≤ (N g)^2 ∧
    (Bare.attach g).game.membershipCount ≤ (N g)^3 := by
  have t := fit g
  refine ⟨Forward.memberships _,?_,?_⟩
  · rw [FiniteCGS.shared_exact,Nat.pow_two]
    exact Nat.mul_le_mul (show g.players.val ≤ N g by omega) (by omega)
  · apply Nat.le_trans (FiniteCGS.charged_signature _)
    apply Nat.pow_le_pow_left
    change g.players.val+g.states.val+_ ≤ _
    omega

end ATL.Encoding.Listed.Forward.Common
