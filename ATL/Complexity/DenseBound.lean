import ATL.Complexity.ATLBound

/-! No cache, flat labels or program image is required on entry.
The initial image and all work banks may contain arbitrary data. -/
namespace ATL.Complexity.DenseBound
open Encoding WordPath SharedTable ATLBound
open PrefixImage (Image)
open IndexMemory (Bank)
open PrefixBuildTrace (strategic)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
variable (t : MenuBanks.Table) (old : Image) (u : IndexKernel.Input)
  (scratch ids bits out : Bank)
local notation "D" => TreeDriver.Data.mk (dense x) u ids bits out
local notation "B" => LabelSchedule.limit K Q P M f.decode.nodeCount
local notation "T" => strategic (Instructions.code f)

def Query (time : Nat) :=
  Solves x f (LabelBoot.machine D (.dense t) old f) (.converting (.load 0 0 scratch))
    (max (LabelPackRow.limit Q P) (B)) (LabelBoot.run D (.dense t) old f scratch) out time

def budget (k q p m n r : Nat) :=
  q*(5*p+3)+2 + (5*n+(4*k+2)*r+2) + (4*(q*k)+485*m*n)

theorem solve : Query x f t old u scratch ids bits out (budget K Q P M N (T)) := by
  obtain ⟨n,k,_,b,g,v,w,path,l,o⟩ :=
    LabelBootPath.paired x (.dense t) u scratch ids bits out f old trivial
  apply certify x f path rfl _ (region x f l o)
  · intro fuel h
    rw [LabelBoot.run,stops path rfl h]
    rfl
  · have := FetchDense.upper x f
    rw [TreePath.allowance,PrefixBuildTrace.cost,Instructions.code_length] at k
    unfold LabelConvert.cost budget
    omega

theorem setup : budget K Q P M N (T) ≤
    500*(M*N+Q*K+Q*P+K*T) := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h : 0 < N := by cases f.decode <;> simp [Formula.nodeCount]
  have low : 1 ≤ M := by omega
  have := Nat.le_mul_of_pos_right M h
  have := Nat.le_mul_of_pos_left (N) low
  have l : T ≤ N := by
    rw [← Instructions.code_length]
    exact List.length_filterMap_le _ _
  unfold budget
  rw [Nat.mul_add Q (5*P),Nat.mul_left_comm Q 5,Nat.mul_comm Q 3,
    Nat.add_mul (4*K),Nat.mul_assoc 4 K,Nat.mul_assoc 485]
  omega

end ATL.Complexity.DenseBound
