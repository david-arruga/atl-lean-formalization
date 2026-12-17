import ATL.Complexity.SATLayout

/-! Read addresses and variants using only the final tape and the
input length. No subtree equality test occurs in this readout. -/
namespace ATL.Complexity.SATReadRows
open Encoding SATStamp SATLayout SATVirtual DecisionLink

def variants : List Kind := [.plain,.negative,.step,.negStep]
def rowAt (v : Tape size) (i : Nat) (k : Kind) :=
  SATPins.decode (TrackProduct.read 16 SATFlags.space (exchange (v i))).1 (index k)
def group (v : Tape size) (i : Nat) :=
  (variants.filter (rowAt v i)).map (Entry.mk i)
def recover (v : Tape size) (n : Nat) := (List.range n).flatMap (group v)

variable (x : FormulaInput)
def output := physical (SATMarkSweep.output x)

theorem written (js : List Nat) (a : Rows) (i : Nat) (k : Kind) :
    SATMarkSweep.fill x a js i (index k) =
      if i ∈ js then SATKeep.bit x i k else a i (index k) := by
  induction js generalizing a with
  | nil => simp [SATMarkSweep.fill]
  | cons j js ih =>
    rw [SATMarkSweep.fill,ih,SATStamp.read]
    by_cases h : i = j <;> simp [h]

theorem bit (i : Nat) (k : Kind) : rowAt (output x) i k =
    if i ∈ SATIndex.positions x then SATKeep.bit x i k else false := by
  simp only [rowAt,output,physical,twice,SATMarkSweep.output,board,TrackProduct.joinTape,
    view,TrackProduct.plain,TrackProduct.unpack,SATPins.roundtrip,written,List.mem_reverse]
  rfl

theorem local_order (w : Word) :
    variants.filter (fun k => decide (k ∈ kinds w)) = kinds w := by
  unfold kinds
  split <;> rfl

def accept (i : Nat) := (BitTrack.read (SATIndex.result x i)).1 && SATVisit.selected x i

theorem at_index (i : Nat) : group (output x) i =
    if accept x i then (groupAt x i).filter (SATPrior.fresh x) else [] := by
  have mark : (BitTrack.read (SATIndex.result x i)).1 = true ↔ i ∈ SATIndex.positions x := by
    simp [SATMarks.marked_iff,Int.ofNat_inj]
  by_cases a : accept x i = true
  · obtain ⟨hit,sel⟩ := Bool.and_eq_true_iff.mp a
    have eq : rowAt (output x) i = fun k =>
        SATPrior.fresh x ⟨i,k⟩ && decide (k ∈ kinds (source x i)) := by
      funext k
      rw [bit,if_pos (mark.mp hit),SATKeep.bit,SATKeep.allowed,sel,Bool.true_and,Bool.and_comm]
    rw [if_pos a,group,eq,← List.filter_filter,local_order,groupAt,List.filter_map]
    rfl
  · have eq : rowAt (output x) i = fun _ => false := by
      funext k
      rw [bit]
      split
      · rename_i h
        have no : SATVisit.selected x i = false := by simpa [accept,mark.mpr h] using a
        simp [SATKeep.bit,SATKeep.allowed,no]
      · rfl
    simp [a,group,eq]

theorem collect (js : List Nat) : js.flatMap (group (output x)) =
    ((js.filter (accept x)).flatMap (groupAt x)).filter (SATPrior.fresh x) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons,at_index,ih,List.filter_cons]
    split <;> simp [List.filter_append]

theorem ordered : recover (output x) (encodeFormula x).length = SATRetain.representatives x := by
  rw [recover,collect,← SATStable.retained,SATVirtual.entries,SATStable.addresses_eq,
    ← SATReadback.marks,SATReadback.addresses,List.filter_filter]
  simp only [Bool.and_comm]
  rfl

theorem closure : (recover (output x) (encodeFormula x).length).map (key x) =
    (TypeElimination.closure x.tree).map SATIntervals.payload := by
  rw [ordered,SATRetain.ordered]

end ATL.Complexity.SATReadRows
