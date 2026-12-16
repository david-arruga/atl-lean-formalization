import ATL.Complexity.ActiveAnswer

/-! The game-side index is independent of the formula. Its live
directory and successor data are linear in the profile count. -/
namespace ATL.Complexity.ActiveSize
open Encoding SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
variable (c : MenuCache.Cache)

def pairs (q : Nat) (c : MenuCache.Cache) :=
  ((List.finRange q).map fun i => (c.rows i.val).size).sum

theorem row (ok : MenuCache.Valid x c) (s : Fin Q) :
    (c.rows s.val).size = (DenseMachine.row (dense x) s).size := by
  obtain ⟨old,e⟩ := ok.2.2.2 s
  rw [e]
  simp [MenuBanks.overlay,DenseMachine.row,EndpointDirectory.pack,spec,
    ← DirectoryScan.eq,DirectoryScan.compile]

theorem count (ok : MenuCache.Valid x c) : pairs Q c + Q ≤ M := by
  have eq : pairs Q c = MenuVolume.active (dense x) := by
    unfold pairs MenuVolume.active MenuVolume.count
    congr 1
    exact List.map_congr_left (fun s _ => row x c ok s)
  rw [eq]
  exact MenuVolume.bound x

/-- Count a size and two bank references per directory row, one successor
row reference and length per state, the pairs, successors and flat labels.
This excludes global headers, formula storage and scratch. -/
def gameWords {k q p : Nat} (d : ActiveSchedule.Input k q p) :=
  5*q + 2*pairs q d.directory +
    ((List.finRange q).map fun i => d.targets[i.val].size).sum + q*p

theorem capacity (ok : MenuCache.Valid x c) (labels : IndexMemory.Bank)
    (b : PrefixImage.Image) (u : IndexKernel.Input) :
    gameWords (ActiveSchedule.Input.mk (k := K) (p := P) (dense x).targets c labels b u) ≤
      6*M+Q*P := by
  have a := count x c ok
  have h := DenseSetup.total x
  unfold DenseTrace.count at h
  simp only [gameWords,h]
  omega

end ATL.Complexity.ActiveSize
