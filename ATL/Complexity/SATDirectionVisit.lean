import ATL.Complexity.SATDirectionChoice

/-! The marker determines both the address and the sign. Return to
the delimiter before deciding whether to enter the child scan. -/
namespace ATL.Complexity.SATDirectionVisit
open Encoding SATDirectionMark SATDirectionTape SATAdapterPorts SATWitnessPort
open SATMatrixTape SATProfileStrip SATSlotCoverage SATRegisterAddress
open DecisionLink DecisionSeq TypeElimination.Voting

def test (y : Bool) := main (programs false y).2
def choose := SATDirectionChoice.select (test false) (test true) (field seek)
def trigger := BooleanLink.machine (fun y _ => y) choose back
def scan := main (SATMatrixScan.machine programs)
def invert {q : Nat} (M : Machine q SATDirectionTape.width) :=
  PaintLink.choose (fun y => stop SATDirectionTape.width (!y)) M
def implication := invert (follow trigger (invert scan))
def visitor := BooleanLink.machine (fun y _ => y) implication jump
def cost (n : Nat) := 2*n+8+SATAdapterGuard.cost n+SATAdapterScan.scanCost n

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (k : Nat) {j : Index x} {l : Nat} {g : Bool}
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "ds" => code (m+m) x.players k
local notation "r" => mark l (sign x e)

theorem direction (a b : SATCanvas.Ink) (pos : 0 < x.players)
    (addr : Address x j l g) (eq : (slots x.tree)[j.val] = target x e) :
    let s := tape r (board (store x k) (SATRegisterTape.tape x a b SATPins.empty))
    ∃ t ≤ 2*B+5+SATAdapterGuard.cost B,
      Call trigger 0 s t (SATWitnessTrigger.hit x e ds) (-3) s := by
  obtain ⟨_,le,h⟩ := SATWitnessPort.guard x e pos k a b addr eq
  have pick (y : Bool) (s : Full) (t : Nat) (z : Bool)
      (q : Call (programs g y).2 l s t z l s) :
      Call choose 0 (tape (mark l y) s) (l+1+t) z l (tape (mark l y) s) := by
    cases y
    · exact SATDirectionChoice.no _ _ (left s (find l false)) (SATDirectionTape.right _ q)
    · exact SATDirectionChoice.yes _ _ (left s (find l true)) (SATDirectionTape.right _ q)
  have p := pick _ _ _ _ h
  have := addr.inside
  exact ⟨_,by omega,BooleanLink.call (fun y _ => y) p (rewind r _ x a b l addr.inside)⟩

theorem negate {q : Nat} {M : Machine q SATDirectionTape.width} {u w : Int}
    {s : Tape SATDirectionTape.width} {t : Nat} {b : Bool} (h : Call M u s t b w s) :
    Call (invert M) u s t (!b) w s :=
  PaintLink.call (fun y => stop SATDirectionTape.width (!y)) h (stopped ..)

theorem route {s : Tape SATDirectionTape.width} {t : Nat} {a b : Bool}
    (h : Call trigger 0 s t a (-3) s)
    (p : a = true → ∃ u ≤ SATAdapterScan.scanCost B, Call scan (-3) s u b (-3) s)
    (q : Call jump (-3) s 3 true 0 s) :
    ∃ u ≤ t+SATAdapterScan.scanCost B+3, Call visitor 0 s u (!a || b) 0 s := by
  cases a with
  | false =>
    exact ⟨_,by omega,BooleanLink.call (fun y _ => y) (negate (fail (invert scan) h)) q⟩
  | true =>
    obtain ⟨_,le,z⟩ := p rfl
    have path := negate (pass h (negate z))
    rw [Bool.not_not] at path
    exact ⟨_,by omega,BooleanLink.call (fun y _ => y) path q⟩

end ATL.Complexity.SATDirectionVisit
