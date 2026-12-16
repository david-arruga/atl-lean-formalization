import ATL.Complexity.RegionSwap

/-! Replace the top frame only after every query has completed. Each
write consumes its buffered bit. A blank ends the pass at the separator. -/
namespace ATL.Complexity.RegionCommit
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion RegionBuffer
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

variable (u : Vector Bool x.states.val) (v : Inner)
local notation "S" => suffix x r st u

open RegionSwap

def copy : Machine 2 width where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ z := match ink z with
    | .input b => ⟨0,pack (.blank : Symbol 1) (replace (inner z) b),.right⟩
    | _ => ⟨1,z,.stay⟩

abbrev machine := DecisionSeq.follow BufferTrip.enter (DecisionSeq.follow copy BufferTrip.home)

variable (t : Report x.states.val)
local notation "A" => RowSelect.clean x (r :: st)
local notation "B" => RowSelect.clean x (t :: st)
local notation "F" => suffix x r st (Report.bits t)

def stage (n : Nat) := tape (mark i (F n)) (mix x r st t n)
local notation "T" => stage x i r st t

theorem step (n : Nat) (lt : n < Q) :
    Path copy ⟨0,L+n,T n⟩ 1 ⟨0,L+n+1,T (n+1)⟩ := by
  have g := ReportSource.gap x r st
  apply write (m := .right) rfl
  · simp only [copy,ink,inner,stage,tape,unpack,mark,if_neg (by omega : L+n ≠ i),
      value x r st t.bits n lt,free,mix,if_neg (by omega : ¬ L+n < L+n),
      if_pos (by omega : L+n < L+((n+1 : Nat) : Int)),replaceAt x r st t n lt]
  · intro j ne
    simp only [stage,tape,mark,mix,RegionBuffer.next x r st t.bits n j ne,
      show j < L+((n+1 : Nat) : Int) ↔ j < L+n by omega]

theorem sweep (n : Nat) (le : n ≤ Q) :
    Path copy ⟨0,L,T 0⟩ n ⟨0,L+n,T n⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    rw [show L+((n+1 : Nat) : Int) = L+n+1 by omega]
    exact join (ih (by omega)) (step x i r st t n le)

theorem writeAll :
    Call copy L (tape (mark i (F 0)) (A)) (Q+1) true (L+Q) (tape (mark i blank) (B)) := by
  have g := ReportSource.gap x r st
  have a := sweep x i r st t Q (by omega)
  rw [stage,stage,before,after,empty] at a
  let w := tape (mark i blank) (B)
  have z : Path copy ⟨0,L+Q,w⟩ 1 ⟨1,L+Q+Motion.stay.offset,w⟩ := by
    apply InputCursor.unchanged rfl rfl
    simp [copy,ink,w,tape,unpack,mark,show L+Q ≠ i by omega,blank]
  rw [show L+Q+Motion.stay.offset = L+Q by simp [Motion.offset]] at z
  exact ⟨1,join a z,rfl⟩

theorem call (h : i < N) :
    Call machine i (tape (F 0) (A)) (2*i+2*D+10) true i (RegionSweep.layout x (t :: st)) := by
  have g := ReportSource.gap x r st
  have a := BufferTrip.reach x i r st (A) h (clean x r st) (F 0)
  have b := BufferTrip.back i (B) (L+Q) (by omega) blank rfl (fun _ => nofun)
  have p := DecisionSeq.pass a (DecisionSeq.pass (writeAll x i r st t) b)
  rw [show i+D+5+(Q+1+(((i : Int)-(L+Q)).toNat+1)) = 2*i+2*D+10 by
    unfold ReportSource.start RegionTape.origin at *; omega] at p
  exact p

end ATL.Complexity.RegionCommit
