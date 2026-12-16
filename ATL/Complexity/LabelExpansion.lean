import ATL.Complexity.LabelBody

namespace ATL.Complexity.LabelExpansion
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

def atom {k p : Nat} : Op k p → Nat
  | .atom _ => 1
  | _ => 0

include fit e h

theorem single (s : RegionProgram.State) (bits : RegionHistory.Bits Q s)
    (ok : (G).legal (Cap) s) (lt : s.row < os.size) :
    ∃ n, n+2*Q*atom os[s.row] ≤ 396*M+68 ∧
      Path R (L) (.fetch s) n (.fetch ((G).tick s)) ∧
      Path A (B) (.base (.fetch s)) (n+2*Q*atom os[s.row]) (.base (.fetch ((G).tick s))) := by
  have sm := DenseArena.states x.game
  have safe : (I).legal (J) (.fetch s) :=
    ⟨Nat.le_of_lt lt,by unfold NextScheduler.bound; omega,fun _ => ok⟩
  have start := LabelFetch.fetch (dense x) t M u b labels D os fit e s safe lt
  have old := FetchStep.fetch (dense x) t M u b D os fit e s safe
  rw [if_pos lt] at old
  let finish := fun o : Op K P =>
    NextScheduler.resume s (RegionInstruction.step D M u s.row s.mem o)
  have both (o : Op K P) (eq : os[s.row] = o) :
      ∃ j, j+2*Q*atom o ≤ 396*M+61 ∧
        Path I (J) (IndexedScheduler.dispatch D M u s o) j (.fetch (finish o)) ∧
        Path A (B) (LabelFetch.dest (dense x) M u labels s o)
          (j+2*Q*atom o) (.base (.fetch (finish o))) := by
    by_cases ne : tag o ≠ 0
    · obtain ⟨n,k,r⟩ := IndexedExpansion.single x u os s bits ok
      have diff : IndexedScheduler.State.fetch (k := K) (q := Q) s ≠ .fetch ((G).tick s) := by
        simp only [RegionProgram.machine,dif_pos lt]
        intro l
        have z := congrArg RegionProgram.State.row (IndexedScheduler.State.fetch.inj l)
        exact Nat.ne_of_lt (Nat.lt_succ_self _) z
      obtain ⟨j,l,g⟩ := LabelBody.tail r diff
      simp only [IndexedScheduler.machine,IndexedScheduler.tick,RegionProgram.machine,dif_pos lt,eq] at g
      have zero : atom o = 0 := by cases o <;> first | rfl | exact False.elim (ne rfl)
      rw [zero,Nat.mul_zero,Nat.add_zero]
      exact ⟨j,by omega,g,LabelBody.same (dense x) t M u b labels D os fit e s o ne g⟩
    · cases o <;> simp only [tag,ne_eq] at ne <;> try contradiction
      rename_i i
      refine ⟨5*Q+6+1,by rw [atom,Nat.mul_one]; omega,
        LabelAtom.prior M u labels D os s i h ok,?_⟩
      rw [atom,Nat.mul_one,show 5*Q+6+1+2*Q = 7*Q+6+1 by omega]
      exact LabelAtom.current (dense x) t M u b labels D os e s i h ok
  obtain ⟨j,l,p,g⟩ := both _ rfl
  obtain ⟨n,v,r⟩ := FetchTrace.path (dense x) t M u b D os fit e p
  rw [← MenuSchedule.dispatch_eq (dense x) t M u fit,FetchTrace.dispatch,FetchTrace.credit] at r
  change n+(6*s.row+6) = j+6*(s.row+1) at r
  rw [show n = j by omega] at v
  simp only [IndexedScheduler.machine,IndexedScheduler.tick,dif_pos lt] at old
  simp only [RegionProgram.machine,dif_pos lt]
  refine ⟨7+j,by omega,join old v,?_⟩
  rw [Nat.add_assoc]
  exact join start g

end ATL.Complexity.LabelExpansion
