import ATL.Complexity.NextInterface

/-! Discharge the endpoint hypotheses at a scheduled X occurrence.
Both temporary word banks may start dirty. -/
namespace ATL.Complexity.NextDispatch
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open NextInterface NextExecution NextCode
variable (s : RegionProgram.State) (c : Vector Bool x.players.val)
  (r : IndexMemory.Rows) (w : IndexMemory.Bank)
local notation "Z" => EndpointWriter.run D (SparseEval.read c) (fun _ => true) M u

theorem dispatch {N : Nat} (live : Live Q s N) :
    let a := args Q M Z s
    let m := memory Z s r w
    (∃ d ≤ 138*M+18, Path (cpu a) (limit Q M N) (NextCall.init m) d (run a m)) ∧
    (cpu a).halt (run a m) = true ∧
    invoke Q M Z s r w = RegionInstruction.step D M u s.row s.mem (.next c) := by
  let mask := SparseEval.read c
  let P := fun _ : Fin Q => true
  let z := SharedArena.emit (spec x) mask P
  have fit : SharedGraph.Fits Q z := (SharedGraph.ready x).valid mask P
  let es := SparseGraph.bounded z.limit (z.first ++ z.second) fit.endpoints
  have sz : z.limit ≤ 2*M := (TableBudget.size x mask P).1
  have len : es.length = 2*M := EndpointRegion.count x mask P
  have eq : (Z).limit = z.limit := (EndpointWriter.holds x mask P u).1
  have h : EndpointBanks.Holds (Z).mem es := (EndpointWriter.holds x mask P u).2
  have l := DenseArena.states x.game
  let v : EndpointWriter.Output := Z
  have aux (y : EndpointWriter.Output) (e : y.limit = z.limit) (p : EndpointBanks.Holds y.mem es) :
      let a := args Q M y s
      let m := memory y s r w
      (∃ d ≤ 138*M+18, Path (cpu a) (limit Q M N) (NextCall.init m) d (run a m)) ∧
      (cpu a).halt (run a m) = true ∧
      invoke Q M y s r w = RegionStack.push (RegionStack.pop s.mem) s.row
        (SparseEval.read (EndpointRegion.next (RegionStack.peek s.mem : Fin Q → Bool) M y)) := by
    obtain ⟨n,b⟩ := y
    change n = z.limit at e
    subst n
    dsimp only
    obtain ⟨⟨d,k,path⟩,out⟩ := call Q M ⟨z.limit,b⟩ s r w live fit.capacity sz es len p
    have bd := ready Q M ⟨z.limit,b⟩ s r w live fit.capacity sz
    have done := (complete (args Q M ⟨z.limit,b⟩ s) (memory ⟨z.limit,b⟩ s r w) (RegionStack.peek s.mem) es bd len p).2.1.1
    exact ⟨⟨d,Nat.le_trans k (cost Q M ⟨z.limit,b⟩ s l sz),path⟩,(halt _ _).mpr done,out⟩
  exact aux v eq h

end ATL.Complexity.NextDispatch
