import ATL.Complexity.SATProfileSearch

/-! A shared cursor ranges over header ones or retained requests.
Both tests start and finish at the common delimiter. -/
namespace ATL.Complexity.SATSizeProbe
open Encoding SATCanvas SATRegisterTape SATRegisterPins SATRegisterEqual
open DecisionLink DecisionSeq TypeElimination.Voting

def header := follow SATRankReturn.jump (follow (liftPins (SATSeek.seek .right))
  (BooleanLink.machine (fun y _ => y) (liftPins SATRegisterBit.bit) SATRankReturn.rewind))
def probe (players : Bool) : SATSlotLogic.Test :=
  if players then ⟨_,header⟩ else ⟨_,SATMatrixCursor.probe⟩
def count (x : FormulaInput) (players : Bool) :=
  if players then x.players else (slots x.tree).length
def cost (n : Nat) := SATRegisterFind.cost n+2*n+15

theorem prefixBit (n k : Nat) (s : Word) (le : k ≤ n) :
    (putHeader n s)[k]? = some (decide (k < n)) := by
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            subst k; rfl
  | succ n ih =>
    cases k with
    | zero => simp [putHeader]
    | succ k => simpa [putHeader] using ih k (by omega)

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)
local notation "T" => input x a b

theorem fits (players : Bool) : count x players < B := by
  have := SATRegisterAddress.capacity x
  cases players
  · exact this
  · simp only [count,if_true,encodeFormula,putFormula,putHeader_length]; omega

theorem call (players : Bool) (k : Nat) (le : k ≤ count x players) :
    SATSlotLogic.Runs (probe players) (-3) (T k) (decide (k < count x players)) (cost B) := by
  let pins := target (some k)
  have back (l : Int) (lo : -3 ≤ l) (hi : l < B) :=
    SATChildQueries.parent (SATQueryTape.stack x b pins) (SATLocalSweep.restore x a l lo hi)
  cases players
  · obtain ⟨_,ht,l,p,h⟩ := SATRegisterFind.call x a b k
    rw [SATRankIndex.total] at p
    have hl : -3 ≤ l ∧ l < B := by
      unfold SATRegisterFind.Post at h
      split at h
      · obtain ⟨j,rfl,lt,_⟩ := h
        constructor <;> omega
      · omega
    exact ⟨_,by unfold cost; omega,BooleanLink.call (fun y _ => y) p (back l hl.1 hl.2)⟩
  · have lt := Nat.lt_of_le_of_lt le (fits x true)
    have seek := lift_call x a b (SATSeek.find x pins .right 0 k (Nat.zero_le _) rfl)
    have bit := SATRegisterBit.read x a b pins k lt
    have eq : (encodeFormula x)[k]? = some (decide (k < count x true)) :=
      prefixBit x.players k _ le
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at eq
    rw [eq] at bit
    exact ⟨_,by unfold cost; omega,pass (SATRankReturn.advance _) (pass seek
      (BooleanLink.call (fun y _ => y) bit (back k (by omega) (by omega))))⟩

end ATL.Complexity.SATSizeProbe
