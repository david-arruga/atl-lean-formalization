import ATL.Complexity.FrozenMap

/-! A common update for safety (empty target) and until. -/
namespace ATL.Complexity.FrozenGate
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

open FrozenTrack FrozenMap
variable (a : Tape 21) (g t : Report x.states.val) (n : Nat)

def saved {q : Nat} (guard goal : Report q) (spent : Nat) (j : Fin q) :=
  freeze (atS guard j) (atS goal j) (decide (spent ≤ j.val))

def store := layer st a (saved g t n)

def gate (z : Symbol 21) (b : Bool) := (z,second z || (first z && b))

variable (c : Vector Bool x.players.val)

def iter : Nat → Report Q
  | 0 => r
  | k+1 => sweep x c (iter k) fun j z => atS t j || (atS g j && z)

def noneAt (q : Nat) : Report q := ⟨Vector.replicate q false,0,0⟩

theorem always :
    iter x (safety x c g 0) g (noneAt Q) c n = safety x c g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iter,ih,safety]
    simp [noneAt,atS]

theorem untilEq :
    iter x (reach x c g t 0) g t c n = reach x c g t n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iter,ih,reach]

abbrev machine := DecisionSeq.follow (lift view RegionNext.machine) (FrozenMap.machine gate)

def time (m : Nat) := RegionNext.time m + (2*m+2*(m*(m+1))+10)

local notation "R" => iter x r g t c
local notation "A" => store x st a g t n

theorem call (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ d ≤ time N, Call machine i (tape A (RegionSweep.layout x (R n :: st))) d true i
      (tape A (RegionSweep.layout x (R (n+1) :: st))) := by
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr (MaskSite.strategic x i c h).1)
  obtain ⟨d,u,p⟩ := RegionNext.call x i (R n) st c h cap
  have f := RegionTape.footprint x (RegionPass.next x c (R n) :: st) (by exact cap)
  have e := FrozenMap.call x i (RegionPass.next x c (R n)) st l (R (n+1)) a
    (saved g t n) (saved g t n) gate (by
      intro j
      simp only [gate,saved,(fields _ _ _).1,(fields _ _ _).2.1,iter,RegionPass.next,
        sweep,atS,Vector.getElem_ofFn])
  exact ⟨_,by unfold time; omega,DecisionSeq.pass (liftCall A p) e⟩

end ATL.Complexity.FrozenGate
