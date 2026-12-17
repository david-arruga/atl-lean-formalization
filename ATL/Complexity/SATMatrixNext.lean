import ATL.Complexity.SATMatrixAll

/-! A single finite controller checks all ordered pairs of retained
requests. The actual slot count appears only in the specification. -/
namespace ATL.Complexity.SATMatrixNext
open Encoding SATCanvas SATMatrixTape SATMatrixLogic SATRegisterTape SATSlotCoverage
open SATCommonVotes SATCommonPairs SATLive SATBankTape TypeElimination.Voting

def matrix (M : Test) := SATMatrixAll.machine true (SATMatrixAll.machine false M)
def machine := matrix SATMatrixPair.machine
def cost (n : Nat) := SATMatrixAll.clock n (SATMatrixAll.clock n (SATMatrixPair.budget n))

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)

theorem first (u v : SATMatrixTape.Row) : pair true v u = save u v := by
  funext z; rfl

theorem second (u v : SATMatrixTape.Row) : pair false u v = save u v := rfl

theorem run (a b : Ink) (s : SATMatrixTape.Row)
    (start : SATRegisterTape.tape x a b SATPins.empty = s)
    (M : Test) (f : Index x → Index x → Bool) (C : Nat)
    (each : ∀ i j, Runs M (-3) (SATMatrixTape.board
      (save (SATRegisterEqual.input x a b i.val) (SATRegisterEqual.input x a b j.val)) s)
        (f i j) C) :
    Runs (matrix M) (-3) (SATMatrixTape.clean s)
      ((List.finRange m).all fun i => (List.finRange m).all (f i))
      (SATMatrixAll.clock B (SATMatrixAll.clock B C)) := by
  rw [← SATMatrixTape.initial,← first,← start]
  subst s
  apply SATMatrixAll.call
  intro i
  rw [SATMatrixCursor.state,first,← second]
  apply SATMatrixAll.call
  intro j
  rw [SATMatrixCursor.state,second]
  exact each i j

theorem call (pos : 0 < x.players) (h : Common x) (v p d : Word)
    (reach : SATBankLoop.Reachable x v) (k : Fin (rows x v).length)
    (cur : SATLiveChecks.Current x v d p k) :
    Runs machine (-3) (SATMatrixTape.clean (SATChildView.clean (atRow x p v d)))
      (SATLiveChecks.next x v k) (cost B) := by
  let a := SATMembership.ink x p (SATSnapshot.bank v d)
  let b := SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits v)
  have start : SATRegisterTape.tape x a b SATPins.empty = SATChildView.clean (atRow x p v d) := by
    rw [SATRegisterTape.tape,SATLocalRead.home,SATQueryTape.clean,SATQueryTape.clean]
    exact SATChildView.blank x p v d
  let f := tested x (rows x v)[k.val] (rows x v)
  have eq : ((List.finRange m).all fun i => (List.finRange m).all (f i)) =
      SATLiveChecks.next x v k := by
    apply Bool.eq_iff_iff.mpr
    rw [SATLiveChecks.next,all_pairs x _ _ h]
    simp [List.all_eq_true,f]
  rw [← eq]
  exact run x a b _ start SATMatrixPair.machine f (SATMatrixPair.budget B)
    (fun i j => SATMatrixPair.call x a b i j h pos v p d reach k cur)

end ATL.Complexity.SATMatrixNext
