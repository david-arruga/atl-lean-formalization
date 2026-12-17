import ATL.Complexity.SATStamp

/-! Move from the classifier exit to the end blank. On the way
back, write a row at every mark, preserving the classified input. -/
namespace ATL.Complexity.SATMarkSweep
open Encoding SATStamp DecisionLink DecisionSeq TickPath SATSite RemainingMarks

def endScan : Machine 3 21 where
  start := 0
  answer q := if q == 2 then some true else none
  transition q z := if q == 1 && (BitTrack.read z).2 == .blank then
    ⟨2,z,.stay⟩ else ⟨1,z,.right⟩

def advance := TrackProduct.lift view (TrackProduct.lift SATFlags.out (SATRoute.onData endScan).2)
def prev := TrackProduct.lift view SATFlags.previous
def next := follow prev node
def loop := DecisionCycle.loop (stop size true) next
def machine := follow advance loop

def price (n : Nat) := 4*(SATKeep.budget n+1)+n+6
def budget (n : Nat) := n+4+(n+1)*price n

variable (x : FormulaInput)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)
local notation "v" => SATPrior.tape x

def fill (a : Rows) : List Nat → Rows
  | [] => a
  | j :: js => fill (row x a j) js

def output := board (fill x blank (SATIndex.positions x).reverse) v

theorem travel : Call endScan (-3) s (B+4) true B s := by
  have first : Path endScan ⟨0,-3,s⟩ 1 ⟨1,-2,s⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl rfl
  have go (n : Nat) (h : n ≤ B+2) :
      Path endScan ⟨1,-2,s⟩ n ⟨1,-2+(n : Int),s⟩ := by
    induction n with
    | zero => simp; exact .refl _
    | succ n ih =>
      have ne := (SATMarks.pending x).dense (-2+n) (by omega) (by omega)
      have step : Path endScan ⟨1,-2+(n : Int),s⟩ 1 ⟨1,-2+(n : Int)+1,s⟩ :=
        InputCursor.unchanged (m := .right) rfl rfl (by simp [endScan,ne])
      rw [show -2+((n+1 : Nat) : Int) = -2+n+1 by omega]
      exact join (ih (by omega)) step
  have mid := go (B+2) (by omega)
  rw [show -2+((B+2 : Nat) : Int) = B by omega] at mid
  have last : Path endScan ⟨1,B,s⟩ 1 ⟨2,B,s⟩ :=
    InputCursor.unchanged (m := .stay) rfl rfl (by
      simp [endScan,SATMarks.unchanged,Machine.initialTape_blank (encodeFormula x) B (.inr (by omega))])
  rw [show B+4 = 1+(B+2)+1 by omega]
  exact ⟨2,join (join first mid) last,rfl⟩

theorem move (a : Rows) {i j : Int} {t : Nat} {b : Bool}
    (h : Call PreviousMark.machine i s t b j s) :
    Call prev i (board a v) t b j (board a v) :=
  TrackProduct.call view (fun k => SATPins.encode (a k)) (SATFlags.move x (SATVisit.track x) h)

theorem sweep (pos : 0 < x.players) (js : List Nat) (i : Nat) (a : Rows)
    (le : i ≤ B) (h : Pending s i js) :
    ∃ t ≤ (js.length+1)*price B,
      Call loop i (board a v) t true (-3) (board (fill x a js) v) := by
  induction js generalizing i a with
  | nil =>
    have last := fail node (move x a (done h))
    exact ⟨_,by simp [price]; omega,DecisionCycle.done (stopped _ _ true) last⟩
  | cons j js ih =>
    obtain ⟨p,rest,lt⟩ := RemainingMarks.step h
    have m := (h.exactMarks j (by omega) (by omega)).mpr ⟨j,by simp,rfl⟩
    obtain ⟨_,ht,w⟩ := four x pos a j m
    obtain ⟨_,hu,tail⟩ := ih j (row x a j) (by omega) rest
    refine ⟨_,?_,DecisionCycle.again (stopped _ _ true) (pass (move x a p) w) tail⟩
    rw [List.length_cons,Nat.succ_mul]
    unfold price at hu ⊢
    omega

theorem call (pos : 0 < x.players) :
    ∃ t ≤ budget B, Call machine (-3) (board blank v) t true (-3) (output x) := by
  have go := TrackProduct.call view (fun j => SATPins.encode (blank j))
    (TrackProduct.call SATFlags.out (SATVisit.track x)
      (SATRoute.onData_call x SATPins.empty SATPins.empty (travel x)))
  obtain ⟨_,le,path⟩ := sweep x pos _ _ blank (Nat.le_refl _) (SATMarks.pending x)
  have size : (SATIndex.positions x).reverse.length ≤ B := by
    rw [SATMarks.size,encodeFormula_length]
    have := nodes_le_payload x.tree (indexWidth x.atoms)
    omega
  exact ⟨_,Nat.add_le_add (Nat.le_refl _) (Nat.le_trans le
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right size 1))),pass go path⟩

end ATL.Complexity.SATMarkSweep
