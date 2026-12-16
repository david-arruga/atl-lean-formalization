import ATL.Complexity.LabelExpansion

/-! Count occurrences in the unexecuted suffix. Repeated atom
identifiers are charged separately. -/
namespace ATL.Complexity.LabelCount
open Encoding PrefixImage SharedTable WordPath IndexMemory EndpointDirectory
open Instructions (Op)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
local notation "D" => pack (spec x)
variable (t : MenuBanks.Table) (u : IndexKernel.Input) (b : Image) (labels : Bank)
  (os : Array (Op x.players.val x.atoms.val))
local notation "A" => LabelSchedule.machine (dense x) t M u b labels
local notation "B" => LabelSchedule.limit K Q P M b.size
local notation "R" => FetchMachine.machine (dense x) t M u b
local notation "L" => FetchMachine.limit K Q P M b.size
local notation "I" => IndexedScheduler.machine D M u os
local notation "J" => NextScheduler.bound K Q M os.size
local notation "G" => RegionProgram.machine D M u os
local notation "Cap" => os.size*Q+os.size
variable (fit : MenuPorts.Matches (dense x) t (pack (spec x))) (e : Matches b os)
  (h : LabelBank.Holds (spec x).labels labels)

def left {k p : Nat} (ops : Array (Op k p)) (i : Nat) :=
  TreeCost.atoms (ops.toList.drop i)

theorem split {k p : Nat} (ops : Array (Op k p)) (i : Nat) (lt : i < ops.size) :
    left ops i = LabelExpansion.atom ops[i] + left ops (i+1) := by
  have l : i < ops.toList.length := by simpa using lt
  unfold left TreeCost.atoms
  rw [List.drop_eq_getElem_cons l,Array.getElem_toList,List.filter_cons]
  cases ops[i] <;> simp [LabelExpansion.atom,Nat.add_comm]

theorem total {k p : Nat} (f : InputFormula k p) :
    left (RegionRoot.code f) 0 = TreeCost.atoms (Instructions.code f) := by
  simp [left,TreeCost.atoms,PrefixImage.order,List.filter_reverse]

include fit e h

theorem path {s y : RegionProgram.State} {j : Nat} (r : Path G (Cap) s j y)
    (last : y.row = os.size) (bits : RegionHistory.Bits Q s) :
    ∃ n, n+2*Q*left os s.row ≤ (396*M+68)*j ∧
      Path R (L) (.fetch s) n (.fetch y) ∧
      Path A (B) (.base (.fetch s)) (n+2*Q*left os s.row) (.base (.fetch y)) := by
  induction r with
  | refl =>
    have endList : os.toList.drop os.size = [] := List.drop_eq_nil_of_le (by simp)
    simp [left,last,TreeCost.atoms,endList]
    exact ⟨.refl _,.refl _⟩
  | @step z y n live ok _ ih =>
    have lt : z.row < os.size := ok.1
    have one : Path G (Cap) z 1 ((G).tick z) := .step live ok (.refl _)
    obtain ⟨a,l,g,p⟩ := LabelExpansion.single x t u b labels os fit e h z bits ok lt
    obtain ⟨d,k,v,w⟩ := ih last (RegionHistory.preserved _ _ _ _ one bits)
    have row : ((G).tick z).row = z.row+1 := by simp [RegionProgram.machine,lt]
    rw [row] at k w
    rw [split os z.row lt,Nat.mul_add,Nat.mul_succ (396*M+68)]
    refine ⟨a+d,by omega,join g v,?_⟩
    rw [show a+d+(2*Q*LabelExpansion.atom os[z.row]+2*Q*left os (z.row+1)) =
      a+2*Q*LabelExpansion.atom os[z.row]+(d+2*Q*left os (z.row+1)) by omega]
    exact join p w

end ATL.Complexity.LabelCount
