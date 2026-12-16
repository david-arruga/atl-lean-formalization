import ATL.Complexity.FetchQuery

/-! Prepared evaluation from a prefix image. All mask words and
atom identifiers are interpreted by the executable fetch path. -/
namespace ATL.Complexity.FetchAnswer
open Encoding EndpointDirectory SharedTable WordPath PathEmbedding IndexMemory FetchDriver
open PrefixImage (Image Represents)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
local notation "D" => pack (spec x)
variable (c : MenuCache.Cache) (d : Dense x.players.val x.states.val x.atoms.val)
  (u : IndexKernel.Input) (ids bits out : Bank) (f : InputFormula x.players.val x.atoms.val) (b : Image)
local notation "N" => f.decode.nodeCount
local notation "O" => RegionRoot.code f
local notation "X" => Input.mk d b u ids bits out
local notation "Y" => NextDriver.Input.mk d (RegionRoot.code f) u ids bits out
local notation "Bound" => FetchMachine.limit K Q P M b.size
local notation "Old" => NextScheduler.bound K Q M f.decode.nodeCount
open FetchQuery

theorem upper : budget Q M N ≤ 477*M*N := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h : 0 < N := by cases f.decode <;> simp [Formula.nodeCount]
  have low : 1 ≤ M := by omega
  have l := Nat.le_mul_of_pos_right M h
  have r := Nat.le_mul_of_pos_left (N) low
  rw [budget,Nat.add_mul,Nat.mul_assoc 396,Nat.mul_assoc 477]
  omega

theorem extra (ok : MenuCache.Valid x c) (labels : d.labels = (dense x).labels)
    (targets : d.targets = (dense x).targets) (h : Represents b f) :
    ∃ n, MenuClock.First (MenuPipeline.machine Y) (MenuQuery.init c Y) n ∧
      MenuClock.First (machine X) (enter X c) (n+6*N+2) := by
  obtain ⟨n,_,_,_,_,a,y,_⟩ := coupled x c d u ids bits out f b ok labels targets h
  exact ⟨n,MenuClock.of_path y rfl,MenuClock.of_path a rfl⟩

theorem agree (ok : MenuCache.Valid x c) (labels : d.labels = (dense x).labels)
    (targets : d.targets = (dense x).targets) (h : Represents b f)
    (clock : Nat) (room : budget Q M N ≤ clock) :
    ∃ w, run X (enter X c) clock = some w ∧
      (∀ i : Fin Q, w i.val = (RegionEval.eval x f).bits[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  obtain ⟨n,k,g,v,w,a,_,e,o⟩ := coupled x c d u ids bits out f b ok labels targets h
  have cap : n+6*N+2 ≤ clock := by
    unfold MenuQuery.budget at k
    unfold budget at room
    rw [Nat.add_mul] at k room
    omega
  rw [SparseEval.agree] at e
  exact ⟨w,by rw [run,stops a rfl cap]; rfl,e,o⟩

theorem semantic (ok : MenuCache.Valid x c) (labels : d.labels = (dense x).labels)
    (targets : d.targets = (dense x).targets) (h : Represents b f)
    (clock : Nat) (room : budget Q M N ≤ clock) (s : Fin Q) :
    (run X (enter X c) clock).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  obtain ⟨w,r,e,_⟩ := agree x c d u ids bits out f b ok labels targets h clock room
  rw [r,Option.map_some,Option.some.injEq,e,← RegionEval.semantic x f s]
  change (RegionEval.eval x f).bits[s.val].toNat = 1 ↔ (RegionEval.eval x f).bits[s.val] = true
  cases (RegionEval.eval x f).bits[s.val] <;> decide

end ATL.Complexity.FetchAnswer
