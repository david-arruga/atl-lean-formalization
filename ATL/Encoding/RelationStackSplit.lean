import ATL.Encoding.RelationStackModels

/-! Restore both model words from the three reversed logs. The
deadline for Split is sufficient even if it reaches ready early. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type} (next : R)

def splitCode : Numbering Split.Mode 6 where
  encode
    | .left => 0
    | .right => 1
    | .players => 2
    | .atoms => 3
    | .merge => 4
    | .ready => 5
  decode i := match i.val with
    | 0 => .left
    | 1 => .right
    | 2 => .players
    | 3 => .atoms
    | 4 => .merge
    | _ => .ready
  decode_encode p := by cases p <;> rfl
  encode_decode i := by revert i; decide

def splitReader : Stage Split.Mode Unit Port where
  start := .left
  input _ _ := none
  answer _ := none
  rule p v :=
    if p = .ready then (.inr (),keepAll) else
      let z := Split.rule p (unpack v)
      (.inl z.1,actions z.2)

theorem split_until (x : Split.State) (d : Nat) (last : (Split.run d x).1 = .ready) :
    ∃ t ≤ d+1, Transfer splitReader x.1 (pack x.2) t () (pack (Split.run d x).2) := by
  induction d generalizing x with
  | zero =>
    change x.1 = .ready at last
    exact ⟨1,by omega,.exit (a := keepAll) rfl (by simp [splitReader,last])⟩
  | succ d ih =>
    by_cases h : x.1 = .ready
    · obtain ⟨p,s⟩ := x
      change p = .ready at h
      subst p
      have stable (n : Nat) : Split.run n (.ready,s) = (.ready,s) := by
        induction n with
        | zero => rfl
        | succ k g => exact g
      rw [stable]
      exact ⟨1,by omega,.exit (a := keepAll) rfl rfl⟩
    obtain ⟨t,le,g⟩ := ih (Split.step x) last
    let z := Split.rule x.1 (Stack.top x.2)
    refine ⟨t+1,by omega,Transfer.more (q := z.1) (a := actions z.2) rfl ?_ ?_⟩
    · simp [splitReader,h,tops,z]
    · rw [actions_eq]
      exact g

def fromSplit : Plan PairLane := route fun
  | .inl (.inl (.inr j)) => if j.val = 3 then some (.inl (.inl (.inl 0))) else none
  | .inr (.inl i) => if i.val = 0 then some (.inl (.inl (.inl 11))) else none
  | .inr (.inr i) => if i.val = 0 then some (.inl (.inl (.inl 14))) else none
  | _ => none

def soloBank (s : Stack.Bank Word) : Data PairLane :=
  joinData (joinData (joinData (pack s) emptyData) emptyData) emptyData

def splitStage :=
  splice (extendStage (extendStage (extendStage splitReader))) (sendTo next fromSplit)

def splitData (l : Reader.Logs) := soloBank (Split.boot l).2

theorem split_out (z : Instance) :
    apply fromSplit (soloBank (Split.finish z).2) = modelData z :=
  pair_ext (sweep_ext rfl rfl) rfl (sweep_ext rfl rfl)

theorem split_run (z : Instance) :
    ∃ t ≤ 3*(pair.bits z).length+5, Transfer (splitStage next) (splitStage next).start
      (splitData (Reader.stackImage z)) t next (modelData z) := by
  obtain ⟨t,le,g⟩ := split_until _ _ (congrArg Prod.fst (Split.splitRun z))
  rw [Split.splitRun] at g
  have b := sent next fromSplit (soloBank (Split.finish z).2)
  rw [split_out] at b
  exact ⟨t+1,by have := Split.cost_le z; omega,splice_run _ _
    (extended_transfer (extended_transfer (extended_transfer g emptyData) emptyData) emptyData) b⟩

end ATL.Encoding.Listed.Relation.StackSweep
