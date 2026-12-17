import ATL.Complexity.SATMatrixPair

/-! Probe the current rank from the delimiter. A miss restores the
delimiter too, so both a failed visit and exhaustion can release the pin. -/
namespace ATL.Complexity.SATMatrixCursor
open Encoding SATCanvas SATMatrixTape SATMatrixLogic SATRegisterCursor SATRegisterAddress
open DecisionLink DecisionSeq TypeElimination.Voting

def probe := BooleanLink.machine (fun y _ => y) SATRegisterFind.locate SATRankReturn.rewind
def present (sign : Bool) : Test := ⟨_,index sign probe⟩
def inc := follow SATRankReturn.jump bump
def price (n : Nat) := SATRegisterFind.cost n+n+4

variable (x : FormulaInput) (a b : Ink) (sign : Bool) (other v : SATMatrixTape.Row)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "T" => SATRegisterEqual.input x a b

def state (k : Nat) := SATMatrixTape.board (pair sign other (T k)) v
def base := SATMatrixTape.board (pair sign other (SATRegisterTape.tape x a b SATPins.empty)) v

local notation "S" => state x a b sign other v
local notation "Z" => base x a b sign other v

theorem start : Call (index sign reset) (-3) Z 8 true (-3) (S 0) :=
  saved sign other v (SATRegisterCursor.start x a b)

theorem release (k : Nat) (le : k ≤ m) :
    ∃ t ≤ 2*B+15, Call (index sign remove) (-3) (S k) t true (-3) Z := by
  have := capacity x
  obtain ⟨_,ht,p⟩ := SATRegisterCursor.clear x a b k (by omega)
  exact ⟨_,ht,saved sign other v p⟩

theorem advance (k : Nat) (lt : k < m) :
    ∃ t ≤ 3*B+18, Call (index sign inc) (-3) (S k) t true (-3) (S (k+1)) := by
  have := capacity x
  obtain ⟨_,ht,p⟩ := SATRegisterCursor.increment x a b 0 k (by omega) (by omega)
  exact ⟨_,by omega,saved sign other v (pass (SATRankReturn.advance _) p)⟩

theorem test (k : Nat) :
    Runs (present sign) (-3) (S k) (decide (k < m)) (price B) := by
  obtain ⟨_,ht,l,p,h⟩ := SATRegisterFind.call x a b k
  rw [SATRankIndex.total] at p
  have hl : -3 ≤ l ∧ l < B := by
    unfold SATRegisterFind.Post at h
    split at h
    · obtain ⟨j,rfl,lt,_⟩ := h
      constructor <;> omega
    · omega
  have q := SATChildQueries.parent (SATQueryTape.stack x b (SATRegisterPins.target (some k)))
    (SATLocalSweep.restore x a l hl.1 hl.2)
  exact ⟨_,by unfold price; omega,saved sign other v (BooleanLink.call (fun y _ => y) p q)⟩

end ATL.Complexity.SATMatrixCursor
