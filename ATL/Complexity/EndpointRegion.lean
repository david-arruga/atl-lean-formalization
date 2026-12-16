import ATL.Complexity.EndpointWriter

/-! Feed the banks directly to both graph algorithms. Agreement
holds for arbitrary initial endpoint contents. -/
namespace ATL.Complexity.EndpointRegion
open Encoding WordPath EndpointDirectory EndpointPair EndpointMachine ActiveMenus SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val
local notation "M" => x.game.transitionCount
local notation "D" => spec x
variable (a : Fin x.players.val → Bool) (P : Fin x.states.val → Bool)
local notation "Z" => SharedArena.emit (spec x) a P
local notation "W" => writer (pack (spec x)) a P x.game.transitionCount
open EndpointWriter WordRegion
variable {q : Nat}
def next (T : Fin q → Bool) (m : Nat) (r : Output) :=
  WordNext.applyIndex T (WordSolve.index r.mem r.limit (2*m) blank) r.limit (2*m)

def solve (player : Bool) (T : Fin q → Bool) (m : Nat) (r : Output) :=
  let result := CounterSolve.run (n := r.limit) (WordSolve.both r.mem r.limit (2*m) store)
    (SparseSolve.owner q player) (SparseSolve.target T) work (3*r.limit+2*(2*m)+2)
  Vector.ofFn fun i : Fin q => result.w.seen i.val == 1

variable (u : IndexKernel.Input) (T : Fin x.states.val → Bool)
local notation "R" => EndpointWriter.run (pack (spec x)) a P x.game.transitionCount u
local notation "H" => SharedGraph.Ready.valid (SharedGraph.ready x) a P
local notation "E" => SparseGraph.bounded (SparseArena.Output.limit Z) (SparseArena.Output.first Z ++ SparseArena.Output.second Z) (SharedGraph.Fits.endpoints H)

theorem count : (E).length = 2*M := by
  rw [SparseGraph.bounded,List.length_pmap]
  exact (TableBudget.size x a P).2

theorem next_eq : next T M (R) = WordNext.region T (Z) := by
  obtain ⟨eq,h⟩ := EndpointWriter.holds x a P u
  have ok := WordSolve.layout E _ store h
  rw [WordNext.agree _ (Z) H,next,eq,← count x a P]
  exact WordNext.correct T E _ ok.1 (H).capacity

theorem solve_eq (player : Bool) : solve player T M (R) = WordRegion.region player T (Z) := by
  obtain ⟨eq,h⟩ := EndpointWriter.holds x a P u
  rw [WordRegion.agree _ _ (Z) H,solve,eq,← count x a P]
  apply Vector.ext
  intro i hi
  simp only [SharedGraph.solve,SparseSolve.region,Vector.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  exact WordSolve.marks E _ _ _ store work h ⟨i,Nat.lt_of_lt_of_le hi (H).capacity⟩

end ATL.Complexity.EndpointRegion
