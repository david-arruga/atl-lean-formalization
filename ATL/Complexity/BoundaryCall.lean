import ATL.Complexity.BoundaryWalk

/-! Supply only the menu guard and stop. All remaining marks, including
the seed at the exclusive table end, are found on the indexed tape. -/
namespace ATL.Complexity.BoundaryCall
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard
variable (x : GameInput) (s : Fin x.states.val) (i : Nat) (st : List (Report x.states.val))
local notation "A" => WordAddress.start x s
local notation "B" => FieldDirectory.finish (GameStream.row true x s)
local notation "H" => ReadoutPrefix.pos x
local notation "R" => ReadoutPrefix.limit x
local notation "N" => List.length (encodeGame x)
local notation "G" => WindowAddress.base x s

open BoundaryWalk BoundaryPositions DecisionSeq
local notation "D" => QueryCleanup.emptyMarks x s

abbrev beginScan := follow BoundarySeek.rewind BoundarySeek.headers
abbrev headerScan := follow (seek (fun _ => true) (save false)) (seek row (save true))
abbrev tableScan := follow (seek stop start) (seek endpoint BoundaryWalk.last)
abbrev machine := follow (follow (follow beginScan headerScan) tableScan) done

def input := work x st empty (D) blank

theorem headers (h : i ∈ ProgramIndex.startsAt x) :
    Call headerScan H (work x st empty (D) (ret i)) (R-H+2) true R
      (work x st (BoundaryWalk.header x) (D) (ret i)) := by
  let v := patch empty H (save false)
  have z := run x i st empty (D) (fun _ => true) (save false) H H (by omega)
    (fun j l u => by omega) rfl
  have g := (order x s i h).1
  have q := run x i st v (D) row (save true) H R (by omega)
    (fun j _ u => (projections x st v (D) (ret i) j).2.2.2.1.trans (before x j u))
    ((projections x st v (D) (ret i) R).2.2.2.1.trans (rowAt x))
  rw [show R-H+2 = H-H+1+(R-H+1) by omega]
  exact pass z q

theorem table (h : i ∈ ProgramIndex.startsAt x) :
    Call tableScan R (work x st (BoundaryWalk.header x) (D) (ret i)) (B-R+2) true B
      (work x st (tagged x s) (D) (ret i)) := by
  obtain ⟨_,l,u,g,_⟩ := order x s i h
  have guard : G < A := by unfold WindowAddress.base; omega
  have a := run x i st (BoundaryWalk.header x) (D) stop start R A (by omega) (by
    intro j _ lt
    rw [BoundaryWalk.stop,(projections x st (BoundaryWalk.header x) (D) (ret i) j).2.1,QueryCleanup.emptyMarks,
      MenuWindow.layout,if_neg (show j ≠ A by omega),Machine.initialTape,if_pos (by omega : j-(A : Int)-1 < 0)]
    split <;> (try split) <;> rfl) (by
    rw [BoundaryWalk.stop,(projections x st (BoundaryWalk.header x) (D) (ret i) A).2.1]
    simp [QueryCleanup.emptyMarks,MenuWindow.layout,show (A : Int) ≠ G by omega])
  let v := patch (BoundaryWalk.header x) A start
  have q := run x i st v (D) endpoint BoundaryWalk.last A B (by omega)
    (fun j z y => interior x s st v (D) (ret i) j (by omega) y)
    (BoundaryPositions.last x s st v (D) (ret i))
  rw [show B-R+2 = A-R+1+(B-A+1) by omega]
  exact pass a q

theorem ready (h : i ∈ ProgramIndex.startsAt x) (r : Report x.states.val) :
    work x (r :: st) (tagged x s) (D) blank = StackReport.input x s r st := by
  have e : ReportShuttle.payload x r x.states.val = fun _ => .blank := by
    funext j
    rw [ReportShuttle.payload,if_neg (by unfold ReportSource.dst; omega)]
  rw [pins x s i h r,StackReport.input,ReportShuttle.state,e]
  rfl

theorem call (h : i ∈ ProgramIndex.startsAt x) (r : Report x.states.val) :
    Call machine i (input x s (r :: st)) (2*i+11) true i (StackReport.input x s r st) := by
  obtain ⟨g,l,u,b,f,z⟩ := order x s i h
  have p := pass (BoundarySeek.toZero x (r :: st) empty (D) i z)
    (BoundarySeek.three x (r :: st) empty (D) i)
  have q := pass (pass (pass p (headers x s i (r :: st) h)) (table x s i (r :: st) h))
    (finish x i (r :: st) (tagged x s) (D) B f)
  rw [ready x s i st h r,show i+6+H+(R-H+2)+(B-R+2)+(i-B+1) = 2*i+11 by omega] at q
  exact q

end ATL.Complexity.BoundaryCall
