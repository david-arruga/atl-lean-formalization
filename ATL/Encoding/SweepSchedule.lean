import ATL.Encoding.ProfileCost

/-! Charges for constructing side lists over the whole stack program.
The list of masks is an accounting device, not required runtime storage. -/
namespace ATL.Encoding.SweepSchedule
open Instructions ProfileCost RegionEval

variable {k p : Nat}

def masks (q : Nat) : Op k p → List (Vector Bool k)
  | .next c => [c]
  | .always c | .until c => List.replicate q c
  | _ => []

def schedule (q : Nat) (f : InputFormula k p) :=
  (code f).reverse.flatMap (masks q)

theorem length (q : Nat) (f : InputFormula k p) :
    (schedule q f).length = rounds q f := by
  unfold schedule
  induction f <;>
    simp only [code,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,masks,List.length_append,
      List.length_replicate,List.length_cons,List.length_nil,rounds] <;> omega

variable (x : GameInput)
local notation "Q" => x.states.val

def generated (cs : List (Vector Bool x.players.val)) :=
  (cs.map fun c => ((List.finRange Q).map (count x.game (fun a => c[a.val]))).sum).sum

theorem batch (cs : List (Vector Bool x.players.val)) :
    generated x cs ≤ cs.length * (2*(x.players.val+1)*x.game.transitionCount) := by
  unfold generated
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (sweep ..)

theorem total :
    generated x (schedule Q x.formula) ≤
      x.formula.decode.nodeCount * Q * x.game.transitionCount * (2*(x.players.val+1)) := by
  apply Nat.le_trans (batch ..)
  rw [length,Nat.mul_comm (2 * _),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (rounds_le x.states.property _))

theorem word {w : Word} (h : decodeGame w = some x) :
    3 * generated x (schedule Q x.formula) ≤ 4*w.length^4 := by
  have fit := GameBounds.decoded h
  have cap := WordBounds.cube fit.nodes fit.states fit.transitions
  have k := fit.players
  have pos := x.players.property
  have le : 2*(x.players.val+1) ≤ 4*w.length := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left 3 (total x))
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul cap le)
  rw [Nat.pow_succ w.length 3,Nat.mul_left_comm]
  exact Nat.le_refl _

end ATL.Encoding.SweepSchedule
