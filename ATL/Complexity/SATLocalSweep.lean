import ATL.Complexity.SATLocalNode

/-! Traverse actual constructor marks. A failing occurrence terminates
the local test early. A final rewind restores the common delimiter. -/
namespace ATL.Complexity.SATLocalSweep
open Encoding SATCanvas SATQueryTape SATLocalRead SATSite SATRoute SATPins
open DecisionLink DecisionSeq RemainingMarks TickPath

def rewind : Machine 2 21 where
  start := 0
  answer q := if q == 1 then some true else none
  transition _ z := if (BitTrack.read z).2 == .blank then ⟨1,z,.stay⟩ else ⟨0,z,.left⟩

def prev := lift (onData PreviousMark.machine).2
def travel := lift (onData SATMarkSweep.endScan).2
def back := lift (onData rewind).2
def loop : Proc := ⟨_,DecisionCycle.loop SATLocalNode.machine.2 prev⟩
def machine : Proc := ⟨_,follow travel (follow prev
  (BooleanLink.machine (fun b _ => b) loop.2 back))⟩

def cost (n : Nat) := 16*price n+n+6
def budget (n : Nat) := n*cost n+3*n+12

variable (x : FormulaInput) (a : Ink)
local notation "src" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

theorem restore (i : Int) (lo : -3 ≤ i) (hi : i < B) :
    Call back i (home x a) ((i+3).toNat+1) true (-3) (home x a) := by
  have move (n : Nat) (lt : -3+(n : Int) < B) :
      Path rewind ⟨0,-3+(n : Int),src⟩ n ⟨0,-3,src⟩ := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      have ne := (SATMarks.pending x).dense (-3+↑(n+1 : Nat)) (by omega) lt
      have step : Path rewind ⟨0,-3+↑(n+1 : Nat),src⟩ 1 ⟨0,-3+(n : Int),src⟩ := by
        have v := InputCursor.unchanged (M := rewind) (s := src) (p := 0) (q := 0)
          (i := -3+↑(n+1 : Nat)) (m := .left) rfl rfl
          (by simp only [rewind,beq_eq_false_iff_ne.mpr ne,if_neg Bool.false_ne_true])
        rw [Motion.offset,show -3+↑(n+1 : Nat)+(-1 : Int) = -3+n by omega] at v
        exact v
      have all := join step (ih (by omega))
      rw [Nat.add_comm 1 n] at all
      exact all
  have v := move (i+3).toNat (by omega)
  rw [show -3+↑(i+3).toNat = i by omega] at v
  have last : Path rewind ⟨0,-3,src⟩ 1 ⟨1,-3,src⟩ :=
    InputCursor.unchanged (m := .stay) rfl rfl (by simp only [rewind,SATMarks.contents]; rfl)
  exact SATQueryTape.call x a (onData_call x empty empty (M := rewind) ⟨1,join v last,rfl⟩)

theorem previous {i j : Int} {t : Nat} {b : Bool}
    (h : Call PreviousMark.machine i src t b j src) :
    Call prev i (home x a) t b j (home x a) :=
  SATQueryTape.call x a (onData_call x empty empty h)

theorem sweep (pos : 0 < x.players) (js : List Nat) (i : Nat)
    (m : Mark x i) (h : Pending src i js) :
    ∃ t ≤ (js.length+1)*cost B, ∃ l : Int, -3 ≤ l ∧ l ≤ i ∧
      Call loop.2 i (home x a) t ((i :: js).all (SATLocalNode.accepts x a)) l (home x a) := by
  induction js generalizing i with
  | nil | cons j js ih =>
    obtain ⟨_,ht,path⟩ := SATLocalNode.call x a pos i m
    obtain ⟨lt,le⟩ := SATLocate.bounds x i m
    rw [List.all_cons,Nat.succ_mul]
    cases c : SATLocalNode.accepts x a i <;> rw [c] at path
    · exact ⟨_,by unfold cost; omega,i,by omega,by omega,DecisionCycle.reject prev path⟩
    rw [Bool.true_and]
    first
    | exact ⟨_,by unfold cost; omega,-3,by omega,by omega,
        DecisionCycle.done path (previous x a (RemainingMarks.done h))⟩
    | obtain ⟨move,tail,low⟩ := RemainingMarks.step h
      have mj := (h.exactMarks j (by omega) (by omega)).mpr ⟨j,by simp,rfl⟩
      obtain ⟨_,hu,l,lo,hi,d⟩ := ih j mj tail
      refine ⟨_,?_,l,lo,by omega,DecisionCycle.again path (previous x a move) d⟩
      rw [List.length_cons]
      unfold cost at hu ⊢
      omega

theorem call (pos : 0 < x.players) :
    SATQueryLogic.Tests machine (-3) (home x a)
      ((SATIndex.positions x).reverse.all (SATLocalNode.accepts x a)) (budget B) := by
  have count := SATMarks.size x
  have nonempty : 0 < x.tree.decode.nodeCount := by
    cases x.tree <;> simp [InputFormula.decode,Formula.nodeCount]
  have len : (SATIndex.positions x).reverse.length ≤ B := by
    rw [count,encodeFormula_length]
    have := nodes_le_payload x.tree (indexWidth x.atoms)
    omega
  have go : Call travel (-3) (home x a) (B+4) true B (home x a) :=
    SATQueryTape.call x a (onData_call x empty empty (SATMarkSweep.travel x))
  have pend := SATMarks.pending x
  cases e : (SATIndex.positions x).reverse with
  | nil => rw [e,List.length_nil] at count; omega
  | cons i js =>
    rw [e] at pend len
    obtain ⟨step,tail,lt⟩ := RemainingMarks.step pend
    have m := (pend.exactMarks i (by omega) (by omega)).mpr ⟨i,by simp,rfl⟩
    obtain ⟨_,ht,l,lo,hi,path⟩ := sweep x a pos js i m tail
    have cap := Nat.le_trans ht (Nat.mul_le_mul_right (cost B) len)
    have last := restore x a l lo (by omega)
    exact ⟨_,by unfold budget; omega,pass go (pass (previous x a step)
      (BooleanLink.call (fun b _ => b) path last))⟩

end ATL.Complexity.SATLocalSweep
