import ATL.Encoding.WordAddress

/-! A bound for restarting at the first bit for each requested successor.
Address computation and the cost of moving work heads are not included. -/
namespace ATL.Encoding.ProbeBudget
open WordAddress ProfileRank

variable (x : GameInput)
local notation "Q" => x.states.val

abbrev Request := (s : Fin Q) × Joint (x.rows s).menus

/-- Prefix through the last bit of the selected successor, counted from
the beginning of the pointed word. -/
def distance (u : Request x) := address x u.1 u.2 + indexWidth Q

theorem single {w : Word} (h : decodeGame w = some x) (u : Request x) :
    distance x u ≤ w.length ∧
    accumulate (x.rows u.1).menus u.2 0 < w.length ∧
    (readIndex Q (w.drop (address x u.1 u.2))).map Prod.fst =
      some (x.game.transition u.1 u.2) := by
  refine ⟨?_,?_,read x h u.1 u.2⟩
  · rw [(decodeGame_iff ..).mp h]
    exact range x u.1 u.2
  · rw [from_zero]
    exact Nat.lt_of_lt_of_le (below _ _) (Nat.le_trans (GameBounds.local_entries x _)
      (GameBounds.decoded h).transitions)

theorem sequence {w : Word} (h : decodeGame w = some x) (us : List (Request x)) :
    (us.map (distance x)).sum ≤ us.length*w.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (single x h u).1

/-- Uniform in the requests, allowing repeated queries. This envelope
does not require materializing a request log at runtime. -/
theorem budget {w : Word} (h : decodeGame w = some x) (us : List (Request x))
    (le : us.length ≤ (RegionEval.eval x x.formula).probes) :
    3 * (us.map (distance x)).sum ≤ w.length^4 ∧
    3 * (us.length * x.players.val) ≤ w.length^4 := by
  have p := Nat.le_trans (Nat.mul_le_mul_left 3 le) (WordBounds.result h).table
  have b : 3 * (us.length * w.length) ≤ w.length^4 := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ p
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (sequence x h us)) b,
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (GameBounds.decoded h).players)) b⟩

end ATL.Encoding.ProbeBudget
