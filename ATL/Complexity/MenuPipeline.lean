import ATL.Complexity.MenuSchedule

/-! The packed array witnesses legality only. Execution binds the
two banks from the completed preparation phase and the original input. -/
namespace ATL.Complexity.MenuPipeline
open EndpointDirectory WordPath PathEmbedding

inductive State (k q : Nat) where
  | preparing (v : MenuController.State q)
  | evaluating (t : MenuBanks.Table) (m : Nat) (v : IndexedScheduler.State k q)
  | projecting (v : WordISA.State RootCopy.PC)

variable {k q p B b : Nat} (x : NextDriver.Input k q p)

def tick : State k q → State k q
  | .preparing v =>
    match v with
    | .done m t => .evaluating t m (.fetch (RegionRoot.init x.ids x.bits))
    | _ => .preparing (MenuController.tick x.data v)
  | .evaluating t m v =>
    match v with
    | .done s => .projecting (RootCopy.init s.mem x.output)
    | _ => .evaluating t m (MenuSchedule.tick x.data t m x.endpoints x.code v)
  | .projecting v => .projecting ((RootCopy.cpu q).tick v)

def legal (B : Nat) : State k q → Prop
  | .preparing v =>
    let z := MenuController.machine x.data
    q ≤ B ∧ (z.halt v = false → ∃ l ≤ B, z.legal l v)
  | .evaluating t m v =>
    let l := NextScheduler.bound k q m x.code.size
    l ≤ B ∧ ∃ d, MenuPorts.Matches x.data t d ∧
      let z := IndexedScheduler.machine d m x.endpoints x.code
      z.halt v = false → z.legal l v
  | .projecting v => (RootCopy.cpu q).legal B v

def machine : Machine (State k q) := ⟨tick x,legal x,fun v => match v with
  | .projecting w => (RootCopy.cpu q).halt w
  | _ => false⟩

theorem setup (l : b ≤ B) (h : q ≤ B) :
    Embeds (MenuController.machine x.data) (machine x) b B State.preparing where
  live _ _ := rfl
  legal _ _ ok := ⟨h,fun _ => ⟨b,l,ok⟩⟩
  tick v e := by cases v <;> first | rfl | contradiction

theorem schedule (t : MenuBanks.Table) (d : Data q p) (m : Nat)
    (h : MenuPorts.Matches x.data t d) (l : NextScheduler.bound k q m x.code.size ≤ B) :
    Embeds (IndexedScheduler.machine d m x.endpoints x.code) (machine x)
      (NextScheduler.bound k q m x.code.size) B (State.evaluating t m) where
  live _ _ := rfl
  legal _ _ ok := ⟨l,d,h,fun _ => ok⟩
  tick v e := by
    simp only [machine,tick,MenuSchedule.same x.data t m x.endpoints x.code h]
    cases v <;> first | rfl | contradiction

theorem projection :
    Embeds (RootCopy.cpu q) (machine x) B B State.projecting where
  live _ e := e
  legal _ _ ok := ok
  tick _ _ := rfl

end ATL.Complexity.MenuPipeline
