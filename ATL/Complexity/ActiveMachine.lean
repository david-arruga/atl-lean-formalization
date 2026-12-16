import ATL.Complexity.ActiveReplay
import ATL.Complexity.LabelRoot

/-! Indexed evaluation followed by all q output stores. Dense records
occur only in the proof of legality, never in the executable tick. -/
namespace ATL.Complexity.ActiveMachine
open WordPath PathEmbedding SharedTable
open IndexMemory (Bank)
open ActiveSchedule (Input)

inductive State (k q : Nat) where
  | eval (r : LabelSchedule.State k q)
  | copy (v : WordISA.State RootCopy.PC)

variable {k q p B l : Nat} (x : Input k q p) (out : Bank)

def start (ids bits : Bank) : State k q :=
  .eval (.base (.fetch (RegionRoot.init ids bits)))

def tick : State k q → State k q
  | .eval (.base (.done z)) => .copy (RootCopy.init z.mem out)
  | .eval r => .eval (ActiveSchedule.tick x r)
  | .copy v => .copy ((RootCopy.cpu q).tick v)

def legal (B : Nat) : State k q → Prop
  | .eval (.base (.done z)) => z.row ≤ B
  | .eval r => ∃ d : Dense k q p, d.targets = x.targets ∧
      LabelSchedule.legal d x.directory.rows x.directory.volume x.endpoints x.code B r
  | .copy v => ∃ a ≤ B, (RootCopy.cpu q).legal a v

def machine : Machine (State k q) :=
  ⟨tick x out,legal x,fun s => match s with
    | .eval _ => false
    | .copy v => (RootCopy.cpu q).halt v⟩

def run (ids bits : Bank) (fuel : Nat) : Option Bank :=
  match execute (machine x out) fuel (start ids bits) with
  | .copy ⟨.done,_,m⟩ => some m.tmp
  | _ => none

theorem projection (h : l ≤ B) :
    Embeds (RootCopy.cpu q) (machine x out) l B State.copy where
  live _ e := e
  legal _ _ ok := ⟨l,h,ok⟩
  tick _ _ := rfl

theorem evaluation (d : Dense k q p) (c : MenuCache.Cache)
    (labels : Bank) (b : PrefixImage.Image) (u : IndexKernel.Input) :
    Embeds (LabelSchedule.machine d c.rows c.volume u b labels)
      (machine (Input.mk (k := k) (p := p) d.targets c labels b u) out) B B State.eval where
  live _ _ := rfl
  legal r e ok := by
    cases r with
    | atom => exact ⟨d,rfl,ok⟩
    | base s => cases s <;> first | contradiction | exact ⟨d,rfl,ok⟩
  tick r e := by
    change tick _ out (.eval r) = .eval (LabelSchedule.tick _ _ _ _ _ _ r)
    rw [← ActiveReplay.step d c labels b u r]
    cases r with
    | atom => rfl
    | base s => cases s <;> first | rfl | contradiction

end ATL.Complexity.ActiveMachine
