import ATL.Complexity.WorkFinish

/-! The operand slot doubles as the result slot. Safety consumes one
row, until consumes two. A caller retains these registers while the
worklist has a separate register file. -/
namespace ATL.Complexity.TemporalPorts
open WordISA WordPath IndexMemory

inductive PC where
  | start | skip | read | scale | dest | ready
  | first | test | mark | flip | offset | save | inc | install | done

def code (player : Bool) : PC → Ins PC
  | .start => .calc .j .sub .top .one (if player then .read else .skip)
  | .skip => .calc .j .sub (.reg .j) .one .read
  | .read => .load .src .ids (.reg .j) .scale
  | .scale => .calc .src .mul (.reg .src) .q .dest
  | .dest => .calc .dst .mul .row .q .ready
  | .ready => .stop
  | .first => .calc .i .add .zero .zero .test
  | .test => .lt (.reg .i) .q .mark .install
  | .mark => .load .h .tmp (.reg .i) .flip
  | .flip => if player then .calc .v .sub .one (.reg .h) .offset
      else .calc .v .add .zero (.reg .h) .offset
  | .offset => .calc .u .add (.reg .dst) (.reg .i) .save
  | .save => .save .bits (.reg .u) (.reg .v) .inc
  | .inc => .calc .i .add (.reg .i) .one .test
  | .install => .save .ids (.reg .j) .row .done
  | .done => .stop

abbrev cpu (a : Args) (player : Bool) := machine a (code player)
abbrev Config := State PC
def arity (player : Bool) := if player then 1 else 2
def flip (player b : Bool) := if player then !b else b

variable (a : Args) (m : Mem) (player : Bool)
def slot := a.top-arity player
def base := m.ids (slot a player)*a.q
def dest := a.row*a.q
def regs : File := ⟨0,slot a player,0,0,0,base a m player,dest a⟩

structure Valid (B : Nat) : Prop where
  live : arity player ≤ a.top
  depth : a.top ≤ a.row
  row : a.row ≤ B
  cap : a.q ≤ a.n
  room : a.n+a.e ≤ B
  ref : m.ids (slot a player) < a.row
  space : dest a+a.q ≤ B

variable {B : Nat} (h : Valid a m player B)
include h

theorem one : 1 ≤ B := by
  have l := h.live
  have := h.depth
  have := h.row
  unfold arity at l
  split at l <;> omega

theorem child : base a m player+a.q ≤ dest a := by
  have e := Nat.mul_le_mul_right a.q h.ref
  rw [Nat.succ_mul] at e
  exact e

theorem entry :
    ∃ d ≤ 5, Path (cpu a player) B ⟨.start,zero,m⟩ d ⟨.ready,regs a m player,m⟩ := by
  have cap := h.space
  have c := child a m player h
  have row := h.row
  have depth := h.depth
  have t : a.top ≤ B := by omega
  have q : a.q ≤ B := by omega
  have j : slot a player ≤ B := by unfold slot; omega
  have i : m.ids (slot a player) ≤ B := by have := h.ref; omega
  have b : base a m player ≤ B := by omega
  have r : dest a ≤ B := by omega
  let f := {zero with j := slot a player}
  have p : Path (cpu a player) B ⟨.read,f,m⟩ 3 ⟨.ready,regs a m player,m⟩ :=
    .step rfl ⟨j,i⟩ (.step rfl ⟨i,q,b⟩ (.step rfl ⟨row,q,r⟩ (.refl _)))
  have o := one a m player h
  cases player with
  | true => exact ⟨4,by decide,.step rfl ⟨t,o,j⟩ p⟩
  | false =>
    have l : a.top-1 ≤ B := by omega
    exact ⟨5,by decide,.step rfl ⟨t,o,l⟩ (.step rfl ⟨l,o,j⟩ p)⟩

end ATL.Complexity.TemporalPorts
