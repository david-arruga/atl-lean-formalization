import ATL.Complexity.TemporalInterface

/-! Apply the primitive temporal call to the exact writer output.
The only difference in the input graph is until redirection. -/
namespace ATL.Complexity.TemporalDispatch
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open Instructions (Op)
open TemporalInterface

def guard {q : Nat} (s : RegionProgram.State) (player : Bool) : Fin q → Bool :=
  if player then fun _ => true else RegionStack.peek s.mem

def op {k p : Nat} (player : Bool) (c : Vector Bool k) : Op k p :=
  if player then .always c else .until c

def cpu (q m : Nat) (s : RegionProgram.State) (player : Bool) (z : EndpointWriter.Output) :=
  TemporalCPU.machine (NextInterface.args q m z s)
    (NextInterface.memory z s WordRegion.blank WordRegion.zero)
    player WordRegion.store WordRegion.work

def start (s : RegionProgram.State) (z : EndpointWriter.Output) :=
  TemporalCPU.start (NextInterface.memory z s WordRegion.blank WordRegion.zero)

def result (q m : Nat) (s : RegionProgram.State) (player : Bool) (z : EndpointWriter.Output) :=
  TemporalCPU.output (NextInterface.args q m z s) player

variable (s : RegionProgram.State) (c : Vector Bool x.players.val) (player : Bool)

theorem dispatch {N : Nat} (live : Live Q s player N) :
    let z := EndpointWriter.run D (SparseEval.read c) (guard s player) M u
    ∃ d ≤ 288*M+58, ∃ v, Path (cpu Q M s player z) (limit Q M N) (start s z) d v ∧
      (cpu Q M s player z).halt v = true ∧
      result Q M s player z v = RegionInstruction.step D M u s.row s.mem (op player c) := by
  let y := SharedArena.emit (spec x) (SparseEval.read c) (guard s player)
  let z := EndpointWriter.run D (SparseEval.read c) (guard s player) M u
  have fit : SharedGraph.Fits Q y := (SharedGraph.ready x).valid _ _
  let es := SparseGraph.bounded y.limit (y.first ++ y.second) fit.endpoints
  have eq : z.limit = y.limit := (EndpointWriter.holds x (SparseEval.read c) (guard s player) u).1
  have size : z.limit ≤ 2*M := Nat.le_trans (Nat.le_of_eq eq)
    (TableBudget.size x (SparseEval.read c) (guard s player)).1
  have cap : Q ≤ z.limit := by rw [eq]; exact fit.capacity
  let a := NextInterface.args Q M z s
  let b := NextInterface.memory z s WordRegion.blank WordRegion.zero
  have h := valid Q M z s player live cap size
  have ex : ∃ l : WorklistMap.Edges a.n, l.length = a.e ∧ EndpointBanks.Holds b.input l := by
    change ∃ l : WorklistMap.Edges z.limit, l.length = 2*M ∧ EndpointBanks.Holds z.mem l
    rw [eq]
    exact ⟨es,EndpointRegion.count x _ _,(EndpointWriter.holds x _ _ u).2⟩
  obtain ⟨l,len,input⟩ := ex
  obtain ⟨⟨d,k,p⟩,stop,out⟩ := TemporalReference.call a b player WordRegion.store
    WordRegion.work (arg Q s player) l h (canonical Q M z s player live) len input
  have sm := DenseArena.states x.game
  change d ≤ 63*z.limit+78*(2*M)+6*Q+58 at k
  refine ⟨d,by omega,_,p,stop,?_⟩
  exact out.trans (by cases player <;> rfl)

end ATL.Complexity.TemporalDispatch
