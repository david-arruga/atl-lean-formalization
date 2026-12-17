import ATL.Complexity.SATAdapterBoot

/-! A row operation preserves the entire guard board. A guard
operation preserves the entire row pair, including temporary pins. -/
namespace ATL.Complexity.SATAdapterTape
open Encoding SATCanvas SATAdapterTracks SATRegisterTape DecisionLink DecisionSeq TrackProduct

abbrev W := SATChildView.width
abbrev G := SATGuardTape.width
abbrev width := size G W
abbrev Test := Σ q, Machine q SATAdapterTape.width
def board (u : Aux) (s : Tape W) := tape u s
def reverseView : View W G where
  put a b := @TrackProduct.pack G W b a
  get z := (TrackProduct.read G W z).swap
  law a b := by rw [unpack]; rfl

def row {q : Nat} (M : Machine q W) := lift (plain G W) M
def aux {q : Nat} (M : Machine q G) := lift reverseView M

variable {q t : Nat} {i l : Int} {y : Bool}
theorem source {M : Machine q W} {s v : Tape W} (u : Aux) (h : Call M i s t y l v) :
    Call (row M) i (board u s) t y l (board u v) :=
  TrackProduct.call (plain G W) u h

theorem side {M : Machine q G} {u v : Aux} (s : Tape W) (h : Call M i u t y l v) :
    Call (aux M) i (board u s) t y l (board v s) :=
  TrackProduct.call reverseView s h

def enter := row (follow SATRankReturn.rewind SATRankReturn.jump)
def save (k : SATPins.Key) := row (liftPins (SATPins.write k true .stay))
def restore (k : SATPins.Key) := row (liftPins (SATClear.erase k))
def visit (k : SATPins.Key) (M : Machine q G) :=
  follow (save k) (follow enter (BooleanLink.machine (fun b _ => b) (aux M) (restore k)))

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)
local notation "T" => SATRegisterTape.tape x a b

theorem home (u : Aux) (p : SATPins.Pins) (j : Nat) (lt : j < B) :
    ∃ t ≤ B+7, Call enter j (board u (T p)) t true 0 (board u (T p)) := by
  have h := SATChildQueries.parent (SATQueryTape.stack x b p)
    (SATLocalSweep.restore x a j (by omega) (by omega))
  exact ⟨_,by omega,source u (pass h (SATRankReturn.advance _))⟩

theorem around {M : Machine q G} {u v : Aux} {k : SATPins.Key} (p : SATPins.Pins)
    (free : p k = none) (j : Nat) (lt : j < B) (h : Call M 0 u t y 0 v) :
    ∃ z ≤ t+2*B+16, Call (visit k M) j (board u (T p)) z y j (board v (T p)) := by
  let r := SATPins.update p k (some j)
  have mark := source u (lift_call x a b (SATTrial.put x p k j free))
  obtain ⟨_,ht,go⟩ := home x a b u r j lt
  have e : r k = some j := by simp [r,SATPins.update]
  have clear := SATClear.remove x r k 0 j (Nat.zero_le _) e
  have eq : SATPins.update r k none = p := by
    funext l
    by_cases he : l = k
    · subst l; simp [SATPins.update,free]
    · simp [SATPins.update,r,he]
  rw [eq] at clear
  exact ⟨_,by omega,pass mark (pass go (BooleanLink.call (fun b _ => b) (side (T r) h)
    (source v (lift_call x a b clear))))⟩

end ATL.Complexity.SATAdapterTape
