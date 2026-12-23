import ATL.Encoding.ArrivalCommonBudget

/-! Compare both outputs on the same game and input length. Only the
literal bound below concerns the elapsed time of the expansion machine. -/
namespace ATL.Encoding.Listed.Forward.Common
open Wire.Pull.Project.Expand

theorem active_comparison (g : Bare.Game) (h : Active.Varies (Bare.attach g)) :
    (encode (compact g)).length ≤ 19*(N g)^2 + 13*N g ∧
    (result (Bare.table g)).length ≤ Full.duration g ∧
    Full.duration g ≤ 1232*(2*N g)^3 :=
  ⟨quadratic g,Full.output_le g,Full.active g h⟩

theorem separation (C cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧ ¬ Active.Varies (Bare.attach g) ∧
      (encode (compact g)).length ≤ 19*(N g)^2 + 13*N g ∧
      read (encode (compact g)) = some (compact g,[]) ∧
      restore (compact g) = Bare.table g ∧
      C*(N g)^3 < (result (Bare.table g)).length ∧ C*(N g)^3 < Full.duration g := by
  obtain ⟨g,l,h,b,t⟩ := Full.no_uniform_cube C cutoff
  exact ⟨g,l,h,quadratic g,(read_iff ..).mpr (List.append_nil _).symm,exact_table g,b,t⟩

/-- Count actual occurrences on a family with a single varying player,
arbitrarily many references and one repeated underlying successor. -/
theorem diagonal (n : Nat) :
    let g := Full.exampleGame (n+1)
    N g = 5*(n+1)+11 ∧
    localRefs (compact g) = n+1 ∧
    memberships (compact g) = 2*(n+2) ∧
    (Bare.attach g).game.sharedCount = (n+2)^2 ∧
    (Bare.expand (Bare.table g)).memberships = (1+(n+2))*(n+2)^2 := by
  intro g
  let x := Diagonal.game (n+1)
  have c : x.game.transitionCount = n+2 := Diagonal.count _
  have act : active x (0 : Fin 1) = 1 := by
    change ((List.finRange (n+2)).map (Active.mark (x.rows (0 : Fin 1)).menus)).sum = 1
    erw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    have z (i : Fin (n+1)) : Active.mark (x.rows (0 : Fin 1)).menus i.succ = 0 := by
      simp [Active.mark,x,Diagonal.game]
    have o : Active.mark (x.rows (0 : Fin 1)).menus (0 : Fin (n+2)) = 1 := by
      simp [Active.mark,x,Diagonal.game]
    erw [o,List.map_congr_left (g := fun _ => 0) (fun i _ => z i),List.map_const']
    simp
  have deg : degree x (0 : Fin 1) = n+2 := by
    rw [GameBounds.count_eq] at c
    change ((List.finRange 1).map (degree x)).sum = _ at c
    rw [List.finRange_succ] at c
    exact c
  have refs0 := reference_count x (0 : Fin 1)
  change refs _ + _ = n+2 at refs0
  have m := stored_count x (0 : Fin 1)
  rw [act,deg,if_pos (show 1 < x.players.val from (show 1 < n+2 by omega))] at m
  refine ⟨Full.inputSize _,?_,?_,?_,?_⟩
  · change ((List.finRange 1).map fun i => refs (entry x i)).sum = _
    rw [List.finRange_succ]
    change refs (entry x (0 : Fin 1)) = _
    omega
  · change ((List.finRange 1).map fun i => stored (entry x i)).sum = _
    rw [List.finRange_succ]
    change stored (entry x (0 : Fin 1)) = _
    omega
  · change x.game.sharedCount = _
    rw [FiniteCGS.shared_exact,c,Nat.pow_two]; rfl
  · rw [(literal_memberships g).1]
    have t := FiniteCGS.one_state (k := n+2) (p := 1) x.game
    change x.game.membershipCount = _
    erw [t,c,Nat.pow_two]

end ATL.Encoding.Listed.Forward.Common
