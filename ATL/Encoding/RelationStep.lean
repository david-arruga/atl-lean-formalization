import ATL.Encoding.RelationLayout

namespace ATL.Encoding.Listed.Relation.Reader.Serial
open Forward.Stack

variable (g : Bank Word) (w : Word) (o : Logs)

theorem playerStep (f k : Nat) : Sim g (atPC (.players f k) w o) := by
  cases w with
  | nil => cases f <;> rfl
  | cons b w => cases b <;> cases f <;> cases k <;> rfl

theorem atomStep (k p : Nat) : Sim g (atPC (.atoms k p) w o) := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> cases p <;> rfl

theorem stateStep (e : Env) (n : Nat) : Sim g (atPC (.states e n) w o) := by
  obtain ⟨a,k,p⟩ := e
  cases w with
  | nil => rfl
  | cons b w => cases b <;> cases n <;> cases a <;> rfl

theorem indexStep (r : Return) (d a b : Word) : Sim g (atPC (.index r d a b) w o) := by
  cases r with
  | point s | member s _ _ _ =>
    obtain ⟨⟨t,k,p⟩,j⟩ := s
    cases d with
    | nil => rfl
    | cons => cases w <;> cases t <;> rfl

theorem compareStep (r : Return) (d a b : Word) (ok : Bool) :
    Sim g (atPC (.compare r d a b ok) w o) := by
  cases r <;> cases a <;> cases b <;> cases ok <;> rfl

theorem menuStep (s : Loop) (d : Word) (i n : Nat) : Sim g (atPC (.menu s d i n) w o) := by
  obtain ⟨⟨t,k,p⟩,j⟩ := s
  cases w with
  | nil => rfl
  | cons b w => cases b <;> cases n <;> cases t <;> rfl

theorem proposalStep (s : Loop) (d : Word) (i n m : Nat) :
    Sim g (atPC (.proposal s d i n m) w o) := by
  obtain ⟨⟨t,k,p⟩,j⟩ := s
  cases w with
  | nil => rfl
  | cons b w => cases b <;> cases t <;> rfl

set_option maxHeartbeats 1500000 in
theorem simulate (s : State) : Sim g s := by
  rcases s with _ | ⟨p,w,o⟩
  · rfl
  cases p with
  | players => exact playerStep ..
  | atoms => exact atomStep ..
  | states => exact stateStep ..
  | build e n q d => cases n <;> cases d <;> rfl
  | carry e n q d z =>
    cases d with
    | nil => rfl
    | cons b d => cases b <;> rfl
  | unwind e n q d z => cases z <;> rfl
  | turn s d v => cases d <;> rfl
  | index => exact indexStep ..
  | compare => exact compareStep ..
  | rows s d => obtain ⟨e,j⟩ := s; cases j <;> rfl
  | labels s d i => obtain ⟨⟨t,k,p⟩,j⟩ := s; cases p <;> cases w <;> cases t <;> rfl
  | restore s d i => obtain ⟨⟨t,k,p⟩,j⟩ := s; cases i <;> rfl
  | menus s d i => obtain ⟨⟨t,k,p⟩,j⟩ := s; cases k <;> rfl
  | menu => exact menuStep ..
  | proposals s d i n => cases n <;> rfl
  | proposal => exact proposalStep ..
  | members s d i n m => cases m <;> rfl
  | reset s d i => obtain ⟨⟨t,k,p⟩,j⟩ := s; cases i <;> rfl
  | clear e d => obtain ⟨t,k,p⟩ := e; cases t <;> cases d <;> rfl
  | mask k p i => cases k <;> cases w <;> rfl
  | rewind k p i => cases i <;> rfl
  | eof => cases w <;> rfl
  | done => rfl

end ATL.Encoding.Listed.Relation.Reader.Serial
