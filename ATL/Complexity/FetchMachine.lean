import ATL.Complexity.FetchControl

/-! Each fetch has a call and a return. The inherited legality
predicate for the unchanged branches is transported through encode. -/
namespace ATL.Complexity.FetchMachine
open Encoding PrefixImage SharedTable WordPath FetchControl
open Instructions (Op)
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (m : Nat) (u : IndexKernel.Input) (b : Image)

def tick : State k q → State k q
  | .fetch z => .read z (PrefixFetch.start b)
  | .read z r =>
    let g := PrefixFetch.cpu b z.row
    if g.halt r then
      match r.pc with
      | .ready => dispatch d m u b z r.f.src r.f.dst
      | _ => .done z
    else .read z (g.tick r)
  | .writing z a mode r =>
    match r with
    | .done n cur =>
      let y : EndpointWriter.Output := ⟨n,cur.mem⟩
      .running z y mode (StrategicJob.start z y mode)
    | _ => .writing z a mode (MenuReader.tick d t a z mode m r)
  | .running z y mode r =>
    let g := StrategicJob.cpu q m z y mode
    if g.halt r then .fetch (NextScheduler.resume z (StrategicJob.output q m z y mode r))
    else .running z y mode (g.tick r)
  | .point z kind r =>
    let g := BooleanCode.cpu (BooleanDispatch.args q z) kind
    if g.halt r then .fetch (NextScheduler.resume z (BooleanReturn.output r))
    else .point z kind (g.tick r)
  | .done z => .done z

def legal (B : Nat) (r : State k q) : Prop :=
  match r with
  | .read z v =>
    let g := PrefixFetch.cpu b z.row
    z.row ≤ b.size ∧ b.size ≤ B ∧ p ≤ B ∧ k ≤ B ∧ 5 ≤ B ∧
      (g.halt v = false → g.legal B v)
  | _ => ∃ a os v, MenuPorts.Matches d t a ∧ Matches b os ∧
      encode v = r ∧ NextScheduler.bound k q m b.size ≤ B ∧
      (IndexedScheduler.machine a m u os).legal (NextScheduler.bound k q m b.size) v

def machine : Machine (State k q) := ⟨tick d t m u b,legal d t m u b,fun r =>
  match r with | .done _ => true | _ => false⟩

def limit (k q p m n : Nat) := NextScheduler.bound k q m n+p+5

local notation "A" => machine d t m u b
local notation "B" => limit k q p m b.size

theorem call (z : RegionProgram.State) (l : z.row ≤ b.size) :
    PathEmbedding.Embeds (PrefixFetch.cpu b z.row) A (B) (B) (State.read z) where
  live _ _ := rfl
  legal _ _ h := by
    refine ⟨l,?_,?_,?_,?_,fun _ => h⟩ <;> unfold limit NextScheduler.bound <;> omega
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

end ATL.Complexity.FetchMachine
