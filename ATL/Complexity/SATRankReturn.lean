import ATL.Complexity.SATRankCompare

/-! Save the source on the child track. A variable-length parent
computation can return anywhere from the delimiter to the last bit. -/
namespace ATL.Complexity.SATRankReturn
open Encoding SATCanvas SATChildView SATQueryTape SATLocalRead SATPins SATTracks
open SATSlotLogic DecisionLink DecisionSeq TickPath

def hop : Machine 2 SATChildView.width where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ z := ⟨1,z,.right⟩

def jump := follow hop (follow hop hop)
def save := TrackProduct.lift view (lift (keep (write .firstEnd true .stay)))
def erase := TrackProduct.lift view (lift (keep (SATClear.erase .firstEnd)))
def rewind := TrackProduct.lift SATChildQueries.reverseView SATLocalSweep.back
def finish := follow rewind (follow jump erase)
def wrap (M : Proc) : Test :=
  ⟨_,follow save (BooleanLink.machine (fun y _ => y) (parent M).2 finish)⟩

theorem advance (s : Tape SATChildView.width) : Call jump (-3) s 3 true 0 s := by
  have one (i : Int) : Call hop i s 1 true (i+1) s :=
    ⟨1,InputCursor.unchanged (m := .right) rfl rfl rfl,rfl⟩
  exact pass (one (-3)) (pass (one (-2)) (one (-1)))

variable (x : FormulaInput) (a b : Ink) (i : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "pair" => pairTape (home x a) (home x b)
local notation "pinned" => pairTape (home x a) (stack x b (anchor i))

theorem pin : Call save i pair 1 true i pinned :=
  TrackProduct.call view _ (SATQueryTape.call x b
    (keeping empty (SATTrial.put x empty .firstEnd i rfl)))

theorem return_call (l : Int) (lo : -3 ≤ l) (hi : l < B) :
    ∃ t ≤ 2*B+i+15, Call finish l pinned t true i pair := by
  have r := SATChildQueries.parent (stack x b (anchor i)) (SATLocalSweep.restore x a l lo hi)
  have last := SATClear.remove x (anchor i) .firstEnd 0 i (Nat.zero_le _) rfl
  rw [show update (anchor i) .firstEnd none = empty by funext k; cases k <;> rfl] at last
  have q := TrackProduct.call view (home x a) (SATQueryTape.call x b (keeping empty last))
  exact ⟨_,by omega,pass r (pass (advance _) q)⟩

theorem call (M : Proc) (t : Nat) (ans : Bool) (l : Int) (lo : -3 ≤ l) (hi : l < B)
    (h : Call M.2 i (home x a) t ans l (home x a)) :
    Runs (wrap M) i pair ans (t+2*B+i+16) := by
  obtain ⟨_,le,r⟩ := return_call x a b i l lo hi
  have p := SATChildQueries.parent (stack x b (anchor i)) h
  exact ⟨_,by omega,pass (pin x a b i) (BooleanLink.call (fun y _ => y) p r)⟩

end ATL.Complexity.SATRankReturn
