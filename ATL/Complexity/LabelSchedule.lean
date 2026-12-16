import ATL.Complexity.LabelCall

/-! Intercept the atom tag at fetch return, before any column is
bound. All other calls keep the existing schedule. -/
namespace ATL.Complexity.LabelSchedule
open Encoding PrefixImage SharedTable WordPath IndexMemory
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (m : Nat) (u : IndexKernel.Input) (b : Image) (labels : Bank)

inductive State (k q : Nat) where
  | base (r : FetchControl.State k q)
  | atom (z : RegionProgram.State) (a : Nat) (r : WordISA.State BooleanCode.PC)

def tick : State k q → State k q
  | .base (.read z ⟨.ready,f,_⟩) =>
    if f.src = 0 then .atom z f.dst (LabelCode.start z labels)
    else .base (FetchControl.dispatch d m u b z f.src f.dst)
  | .base r => .base (FetchMachine.tick d t m u b r)
  | .atom z a r =>
    let g := LabelCode.cpu true q p a z
    if g.halt r then .base (.fetch (NextScheduler.resume z (BooleanReturn.output r)))
    else .atom z a (g.tick r)

def limit (k q p m n : Nat) := FetchMachine.limit k q p m n + q*p

def legal (B : Nat) : State k q → Prop
  | .base r =>
    let c := FetchMachine.limit k q p m b.size
    c ≤ B ∧ (FetchMachine.machine d t m u b).legal c r
  | .atom z a r =>
    let g := LabelCode.cpu true q p a z
    a < p ∧ LabelCall.limit q p b.size ≤ B ∧
      (g.halt r = false → g.legal (LabelCall.limit q p b.size) r)

def machine : Machine (State k q) := ⟨tick d t m u b labels,legal d t m u b,fun r =>
  match r with | .base (.done _) => true | _ => false⟩

local notation "A" => machine d t m u b labels
local notation "B" => limit k q p m b.size

theorem cap : LabelCall.limit q p b.size ≤ B := by
  unfold LabelCall.limit BooleanDispatch.limit limit FetchMachine.limit NextScheduler.bound
  omega

theorem call (z : RegionProgram.State) (a : Fin p) :
    PathEmbedding.Embeds (LabelCode.cpu true q p a.val z) A
      (LabelCall.limit q p b.size) (B) (State.atom z a.val) where
  live _ _ := rfl
  legal _ _ h := ⟨a.isLt,cap m b,fun _ => h⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

end ATL.Complexity.LabelSchedule
