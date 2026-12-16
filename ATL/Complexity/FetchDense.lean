import ATL.Complexity.FetchAnswer

/-! Composition with the single dense menu pass. The mixed time
bound includes dispatch and the final failed instruction test. -/
namespace ATL.Complexity.FetchDense
open Encoding EndpointDirectory SharedTable WordPath PathEmbedding IndexMemory FetchDriver
open PrefixImage (Image Represents)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
local notation "D" => pack (spec x)
variable (t : MenuBanks.Table)
  (u : IndexKernel.Input) (ids bits out : Bank) (f : InputFormula x.players.val x.atoms.val) (b : Image)
local notation "N" => f.decode.nodeCount
local notation "O" => RegionRoot.code f
local notation "X" => Input.mk (dense x) b u ids bits out
local notation "Y" => NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out
local notation "Bound" => FetchMachine.limit K Q P M b.size
local notation "Old" => NextScheduler.bound K Q M f.decode.nodeCount

def start {k q : Nat} (t : MenuBanks.Table) : State k q := .preparing (.load 0 0 t)
def budget (k q m n : Nat) := 4*(q*k)+8*q+3*m+10+(396*m+68)*n

theorem path (h : Represents b f) :
    ∃ n ≤ budget K Q M N, ∃ (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path (machine X) (Bound) (start t) n (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  let c : MenuCache.Cache := ⟨MenuController.prepared (dense x) t Q,M⟩
  have ok : MenuCache.Valid x c := ⟨rfl,MenuPorts.ready t x⟩
  obtain ⟨n,k,g,v,w,a,_,e,o⟩ := FetchQuery.coupled x c (dense x) u ids bits out f b ok rfl rfl h
  have sm := DenseArena.states x.game
  have small : M+K ≤ Bound := by unfold FetchMachine.limit NextScheduler.bound; omega
  have low : Q ≤ Bound := by omega
  have y := liftPath (setup X small low) (MenuSetup.path x t)
  refine ⟨MenuSetup.time (dense x)+(n+6*N+2+1),?_,g,v,w,
    join y (.step rfl ⟨low,by intro z; contradiction⟩ a),e,o⟩
  have bnd := MenuVolume.bound x
  unfold MenuQuery.budget at k
  rw [Nat.add_mul] at k
  rw [MenuVolume.exactTime,budget,Nat.mul_add Q,Nat.mul_left_comm Q 4,Nat.add_mul]
  omega

theorem upper : budget K Q M N ≤ 4*(Q*K)+485*M*N := by
  have v := (MenuClock.upper x f).1
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h : 0 < N := by cases f.decode <;> simp [Formula.nodeCount]
  have low : 1 ≤ M := by omega
  have r := Nat.le_mul_of_pos_left (N) low
  unfold MenuClock.budget at v
  rw [Nat.add_mul,Nat.mul_assoc 477] at v
  rw [budget,Nat.add_mul,Nat.mul_assoc 485]
  omega

theorem semantic (h : Represents b f) (clock : Nat) (room : budget K Q M N ≤ clock) (s : Fin Q) :
    (run X (start t) clock).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  obtain ⟨n,k,g,v,w,a,e,o⟩ := path x t u ids bits out f b h
  rw [SparseEval.agree] at e
  rw [run,stops a rfl (Nat.le_trans k room),← RegionEval.semantic x f s]
  simp only [Option.map_some,Option.some.injEq]
  change w s.val = 1 ↔ (RegionEval.eval x f).bits[s.val] = true
  rw [e]
  cases (RegionEval.eval x f).bits[s.val] <;> decide

end ATL.Complexity.FetchDense
