import ATL.Complexity.FetchTrace

/-! The executable driver takes scalar program banks, masks and
indexed game data. Both dense and prepared calls share this control. -/
namespace ATL.Complexity.FetchDriver
open WordPath PathEmbedding SharedTable PrefixImage

structure Input (k q p : Nat) where
  data : Dense k q p
  code : Image
  endpoints : IndexKernel.Input
  ids : IndexMemory.Bank
  bits : IndexMemory.Bank
  output : IndexMemory.Bank

inductive State (k q : Nat) where
  | preparing (v : MenuController.State q)
  | evaluating (c : MenuCache.Cache) (v : FetchControl.State k q)
  | projecting (v : WordISA.State RootCopy.PC)

variable {k q p B l : Nat} (x : Input k q p)

def enter (c : MenuCache.Cache) : State k q :=
  .evaluating c (.fetch (RegionRoot.init x.ids x.bits))

def program (c : MenuCache.Cache) :=
  FetchMachine.machine x.data c.rows c.volume x.endpoints x.code

def tick : State k q → State k q
  | .preparing v =>
    match v with
    | .done m t => enter x ⟨t,m⟩
    | _ => .preparing (MenuController.tick x.data v)
  | .evaluating c v =>
    match v with
    | .done s => .projecting (RootCopy.init s.mem x.output)
    | _ => .evaluating c ((program x c).tick v)
  | .projecting v => .projecting ((RootCopy.cpu q).tick v)

def legal (B : Nat) : State k q → Prop
  | .preparing v =>
    let z := MenuController.machine x.data
    q ≤ B ∧ (z.halt v = false → ∃ b ≤ B, z.legal b v)
  | .evaluating c v =>
    let g := program x c
    let r := FetchMachine.limit k q p c.volume x.code.size
    r ≤ B ∧ (g.halt v = false → g.legal r v)
  | .projecting v => ∃ b ≤ B, (RootCopy.cpu q).legal b v

def machine : Machine (State k q) := ⟨tick x,legal x,fun v => match v with
  | .projecting w => (RootCopy.cpu q).halt w
  | _ => false⟩

theorem setup (a : l ≤ B) (h : q ≤ B) :
    Embeds (MenuController.machine x.data) (machine x) l B State.preparing where
  live _ _ := rfl
  legal _ _ ok := ⟨h,fun _ => ⟨l,a,ok⟩⟩
  tick v e := by cases v <;> first | rfl | contradiction

theorem schedule (c : MenuCache.Cache) :
    let b := FetchMachine.limit k q p c.volume x.code.size
    Embeds (program x c) (machine x) b b (State.evaluating c) := by
  refine ⟨fun _ _ => rfl,fun _ _ h => ⟨Nat.le_refl _,fun _ => h⟩,?_⟩
  intro v e
  cases v <;> first | rfl | contradiction

theorem projection (a : l ≤ B) :
    Embeds (RootCopy.cpu q) (machine x) l B State.projecting where
  live _ e := e
  legal _ _ ok := ⟨l,a,ok⟩
  tick _ _ := rfl

def run (start : State k q) (clock : Nat) : Option IndexMemory.Bank :=
  match execute (machine x) clock start with
  | .projecting ⟨.done,_,m⟩ => some m.tmp
  | _ => none

end ATL.Complexity.FetchDriver
