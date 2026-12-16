import ATL.Complexity.MenuBanks

/-! The scan counts down before loading a menu. Active players use
two stores. Exit reads one successor length and advances both totals. -/
namespace ATL.Complexity.MenuCode
open WordISA MenuBanks SharedTable

inductive PC where
  | test | previous | menu | active | player | radix | advance
  | length | total | source | done

def code : PC → Ins PC
  | .test => .lt .zero (.reg .i) .previous .length
  | .previous => .calc .i .sub (.reg .i) .one .menu
  | .menu => .load .u .link (.reg .i) .active
  | .active => .lt .one (.reg .u) .player .test
  | .player => .save .head (.reg .j) (.reg .i) .radix
  | .radix => .save .degree (.reg .j) (.reg .u) .advance
  | .advance => .calc .j .add (.reg .j) .one .test
  | .length => .load .dst .item (.reg .h) .total
  | .total => .calc .v .add (.reg .v) (.reg .dst) .source
  | .source => .calc .h .add (.reg .h) .one .done
  | .done => .stop

def cpu := WordISA.machine ⟨0,0,0,0,0⟩ code

variable {k q p : Nat} (d : Dense k q p) (s : Fin q)

def menus : IndexMemory.Bank := fun j => if h : j < k then d.menus[s.val][j].val else 0
def lengths : IndexMemory.Bank := fun j => if h : j < q then d.targets[j].size else 0

def memory (r : Row) : Mem :=
  ⟨⟨WordRegion.zero,WordRegion.zero⟩,⟨r.player,r.radix,menus d s,lengths d⟩,
   WordRegion.zero,WordRegion.zero,WordRegion.zero⟩

def atTest (n m : Nat) (r : Row) (u : Nat) : State PC :=
  ⟨.test,⟨n,r.size,u,m,s.val,0,0⟩,memory d s r⟩

def start (m : Nat) (r : Row) := atTest d s k m {r with size := 0} 0

def finish (m : Nat) (r : Row) (u : Nat) : State PC :=
  let v := d.targets[s.val].size
  ⟨.done,⟨0,r.size,u,m+v,s.val+1,0,v⟩,memory d s r⟩

def result (z : State PC) : Row := ⟨z.f.j,z.m.rows.head,z.m.rows.degree⟩

theorem empty (m : Nat) (r : Row) : start d s m r = atTest d s k m (overlay r #[]) 0 := by
  simp [start,overlay]

end ATL.Complexity.MenuCode
