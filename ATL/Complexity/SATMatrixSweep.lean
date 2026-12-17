import ATL.Complexity.SATMatrixNode

/-! Traverse all constructor marks in reverse order. Stop on failure,
then rewind even on the rejecting path. -/
namespace ATL.Complexity.SATMatrixSweep
open Encoding SATCanvas SATSite SATLocalRead SATMatrixLogic SATSlotRule SATMatrixNode
open SATMatrixTape SATChildView SATQuerySweep DecisionLink DecisionSeq RemainingMarks

def prev := work SATSlotSweep.prev
def travel := work SATSlotSweep.travel
def back := work SATSlotSweep.back
def loop (A : Programs) (g : Bool) : Test := ⟨_,DecisionCycle.loop (SATMatrixNode.machine A g).2 prev⟩
def machine (A : Programs) (g : Bool) : Test := ⟨_,follow travel (follow prev
  (BooleanLink.machine (fun y _ => y) (loop A g).2 back))⟩

def cost (n c : Nat) := SATMatrixNode.price n c+n+6
def budget (n c : Nat) := n*cost n c+3*n+12

variable (r : Saved) (x : FormulaInput) (a b : Ink) (A : Programs) (G : Guards) (C : Nat) (g : Bool)
local notation "src" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)
local notation "pair" => SATMatrixTape.board r (pairTape (home x a) (home x b))

theorem previous {i j : Int} {t : Nat} {y : Bool}
    (h : Call PreviousMark.machine i src t y j src) :
    Call prev i pair t y j pair :=
  working r (SATSlotSweep.previous x a b h)

theorem sweep (pos : 0 < x.players) (impl : Implements r x a b A G C) (js : List Nat) (i : Nat)
    (m : Mark x i) (h : Pending src i js) :
    ∃ t ≤ (js.length+1)*cost B C, ∃ l : Int, -3 ≤ l ∧ l ≤ i ∧
      Call (loop A g).2 i pair t ((i :: js).all (check x (words x a) (words x b) G g)) l pair := by
  induction js generalizing i with
  | nil | cons j js ih =>
    obtain ⟨_,ht,path⟩ := SATMatrixNode.call r x a b A G C pos impl g i m
    obtain ⟨lt,le⟩ := SATLocate.bounds x i m
    rw [List.all_cons,Nat.succ_mul]
    cases c : check x (words x a) (words x b) G g i <;> rw [c] at path
    · exact ⟨_,by unfold cost; omega,i,by omega,by omega,DecisionCycle.reject prev path⟩
    rw [Bool.true_and]
    first
    | exact ⟨_,by unfold cost; omega,-3,by omega,by omega,
        DecisionCycle.done path (previous r x a b (RemainingMarks.done h))⟩
    | obtain ⟨move,tail,low⟩ := RemainingMarks.step h
      have mj := (h.exactMarks j (by omega) (by omega)).mpr ⟨j,by simp,rfl⟩
      obtain ⟨_,hu,l,lo,hi,d⟩ := ih j mj tail
      refine ⟨_,?_,l,lo,by omega,DecisionCycle.again path (previous r x a b move) d⟩
      rw [List.length_cons]
      unfold cost at hu ⊢
      omega

theorem call (pos : 0 < x.players) (impl : Implements r x a b A G C) :
    Runs (machine A g) (-3) pair
      ((SATIndex.positions x).reverse.all (check x (words x a) (words x b) G g)) (budget B C) := by
  have count := SATMarks.size x
  have nonempty : 0 < x.tree.decode.nodeCount := by
    cases x.tree <;> simp [InputFormula.decode,Formula.nodeCount]
  have len : (SATIndex.positions x).reverse.length ≤ B := by
    rw [count,encodeFormula_length]
    have := nodes_le_payload x.tree (indexWidth x.atoms)
    omega
  have go : Call travel (-3) pair (B+4) true B pair :=
    working r (TrackProduct.call view (home x a) (SATQueryTape.call x b (SATRoute.onData_call x SATPins.empty SATPins.empty (SATMarkSweep.travel x))))
  have pend := SATMarks.pending x
  cases e : (SATIndex.positions x).reverse with
  | nil => rw [e,List.length_nil] at count; omega
  | cons i js =>
    rw [e] at pend len
    obtain ⟨step,tail,lt⟩ := RemainingMarks.step pend
    have m := (pend.exactMarks i (by omega) (by omega)).mpr ⟨i,by simp,rfl⟩
    obtain ⟨_,ht,l,lo,hi,path⟩ := sweep r x a b A G C g pos impl js i m tail
    have cap := Nat.le_trans ht (Nat.mul_le_mul_right (cost B C) len)
    have last := working r (TrackProduct.call view (home x a) (SATLocalSweep.restore x b l lo (by omega)))
    exact ⟨_,by unfold budget; omega,pass go (pass (previous r x a b step)
      (BooleanLink.call (fun b _ => b) path last))⟩

end ATL.Complexity.SATMatrixSweep
