import ATL.Complexity.SATFullNode

/-! Inspect every source in reverse order. A failed witness stops
the sweep early and returns the head to the row delimiter. -/
namespace ATL.Complexity.SATFullSweep
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting
open SATFullClaims SATSite RemainingMarks SATIntervals SATLocalRead
open SATLocalSweep (travel prev back)

def loop := DecisionCycle.loop SATFullNode.machine (SATFullView.lift prev)
def machine := follow (SATFullView.lift travel) (follow (SATFullView.lift prev)
  (BooleanLink.machine (fun b _ => b) loop (SATFullView.lift back)))
def cost (n : Nat) := SATFullNode.cost n+n+6
def budget (n : Nat) := n*cost n+3*n+12

variable (x : FormulaInput) (v p d : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "s" => clean (atRow x p v d)
local notation "r" => (rows x v)[i.val]
local notation "a" => SATMembership.ink x p (SATSnapshot.bank v d)
local notation "src" => SATIndex.result x

theorem promote {q : Nat} {M : Machine q space} {l j : Int} {t : Nat} {y : Bool}
    (h : Call M l (home x a) t y j (home x a)) :
    Call (SATFullView.lift M) l s t y j s := by
  rw [home,SATQueryTape.clean] at h
  exact SATFullView.call h

theorem sweep (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (js : List Nat) (k : Nat)
    (m : Mark x k) (h : Pending src k js) :
    ∃ t ≤ (js.length+1)*cost B, ∃ l : Int, -3 ≤ l ∧ l ≤ k ∧
      Call loop k s t ((k :: js).all (atPos x v i)) l s := by
  induction js generalizing k with
  | nil | cons j js ih =>
    obtain ⟨_,ht,path⟩ := SATFullNode.call x v p d i pos reach cur k m
    obtain ⟨lt,le⟩ := SATLocate.bounds x k m
    rw [List.all_cons,Nat.succ_mul]
    cases c : atPos x v i k <;> rw [c] at path
    · exact ⟨_,by unfold cost; omega,k,by omega,by omega,DecisionCycle.reject (SATFullView.lift prev) path⟩
    rw [Bool.true_and]
    first
    | exact ⟨_,by unfold cost; omega,-3,by omega,by omega,
        DecisionCycle.done path (promote x v p d (SATLocalSweep.previous x a (RemainingMarks.done h)))⟩
    | obtain ⟨move,tail,low⟩ := RemainingMarks.step h
      have mj := (h.exactMarks j (by omega) (by omega)).mpr ⟨j,by simp,rfl⟩
      obtain ⟨_,hu,l,lo,hi,rest⟩ := ih j mj tail
      refine ⟨_,?_,l,lo,by omega,DecisionCycle.again path (promote x v p d (SATLocalSweep.previous x a move)) rest⟩
      rw [List.length_cons]
      unfold cost at hu ⊢
      omega

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) :
    ∃ t ≤ budget B, Call machine (-3) s t
      ((SATIndex.positions x).reverse.all (atPos x v i)) (-3) s := by
  have count := SATMarks.size x
  have nonempty : 0 < x.tree.decode.nodeCount := by
    cases x.tree <;> simp [InputFormula.decode,Formula.nodeCount]
  have len : (SATIndex.positions x).reverse.length ≤ B := by
    rw [count,encodeFormula_length]
    have := nodes_le_payload x.tree (indexWidth x.atoms)
    omega
  have go : Call travel (-3) (home x a) (B+4) true B (home x a) :=
    SATQueryTape.call x a (SATRoute.onData_call x SATPins.empty SATPins.empty (SATMarkSweep.travel x))
  have pend := SATMarks.pending x
  cases e : (SATIndex.positions x).reverse with
  | nil => rw [e,List.length_nil] at count; omega
  | cons k js =>
    rw [e] at pend len
    obtain ⟨step,tail,lt⟩ := RemainingMarks.step pend
    have m := (pend.exactMarks k (by omega) (by omega)).mpr ⟨k,by simp,rfl⟩
    obtain ⟨_,ht,l,lo,hi,path⟩ := sweep x v p d i pos reach cur js k m tail
    have cap := Nat.le_trans ht (Nat.mul_le_mul_right (cost B) len)
    have last := SATLocalSweep.restore x a l lo (by omega)
    exact ⟨_,by unfold budget; omega,pass (promote x v p d go) (pass (promote x v p d (SATLocalSweep.previous x a step))
      (BooleanLink.call (fun b _ => b) path (promote x v p d last)))⟩

end ATL.Complexity.SATFullSweep
