import ATL.Complexity.RegionBranch
import ATL.Complexity.BooleanDecision

/-! A restored tag test on the old indexed alphabet selects a new
physical handler. The other branch can retain the previous policy. -/
namespace ATL.Complexity.RegionDispatch
open Encoding Instructions DecisionLink DecisionSeq RegionPass RegionDriver

inductive Tag where
  | next | always | reach
  deriving DecidableEq

def matchesTag {k p : Nat} (tag : Tag) : Op k p → Bool
  | .next _ => tag == .next
  | .always _ => tag == .always
  | .until _ => tag == .reach
  | _ => false

def answerBody (b : Bool) : IndexedSwitch.Body := ⟨1,stop 45 b⟩
def table (tag : Tag) : IndexedSwitch.Table :=
  ⟨answerBody false,answerBody false,answerBody false,answerBody (tag == .next),
    answerBody (tag == .always),answerBody (tag == .reach)⟩

abbrev test (tag : Tag) := RegionLift.lift (IndexedSwitch.machine (table tag))
abbrev fallback := RegionLift.lift (StrategicCases.control BooleanDecision.bodies)

variable (x : GameInput) (o : Op x.players.val x.atoms.val)
local notation "N" => List.length (encodeGame x)
local notation "L" => x.formula.decode.nodeCount

theorem classify (tag : Tag) (i : Nat) (site : i ∈ ProgramIndex.startsAt x) (w : Word)
    (e : (encodeGame x).drop i = put o w) (st : List (Report x.states.val)) :
    Call (test tag) i (RegionSweep.layout x st) 6 (matchesTag tag o) i (RegionSweep.layout x st) := by
  have lt := (RemainingMarks.initial x).below i (List.mem_reverse.mpr site)
  have f := MarkedNeg.cursor x st i (Nat.le_of_lt lt)
  rw [e] at f
  have p := IndexedSwitch.dispatch (table tag) o w (s := IndexedAtom.layoutAt x st)
    (v := IndexedAtom.layoutAt x st) (i := i) (t := 0) (b := matchesTag tag o)
    (by simpa only [IndexedAtom.layoutAt,RowTrack.tape,RowTrack.unpack] using f)
    (by cases o <;> exact stopped _ _ _)
  exact RegionLift.call p

theorem old : Step fallback x o (BooleanDecision.allowed o) (62*(N+2)^3) := by
  intro i site w e st out room g
  obtain ⟨t,l,p⟩ := BooleanDecision.steps_ok x o i site w e st out room g
  exact ⟨t,l,RegionLift.call p⟩

variable {n m : Nat} (tag : Tag) (F : Machine n RegionBuffer.width) (G : Machine m RegionBuffer.width)
abbrev extend := RegionBranch.machine (test tag) F G

variable {x o tag F G} {ok : Bool} {b d : Nat}
theorem hit (eq : matchesTag tag o = true) (h : Step G x o ok b) (le : 6+b ≤ d) :
    Step (extend tag F G) x o ok d := by
  intro i site w e st out room g
  have f := classify x o tag i site w e st
  rw [eq] at f
  obtain ⟨t,l,p⟩ := h i site w e st out room g
  exact ⟨_,by omega,RegionBranch.rightCall F f p⟩

theorem miss (eq : matchesTag tag o = false) (h : Step F x o ok b) (le : 6+b ≤ d) :
    Step (extend tag F G) x o ok d := by
  intro i site w e st out room g
  have f := classify x o tag i site w e st
  rw [eq] at f
  obtain ⟨t,l,p⟩ := h i site w e st out room g
  exact ⟨_,by omega,RegionBranch.leftCall G f p⟩

end ATL.Complexity.RegionDispatch
