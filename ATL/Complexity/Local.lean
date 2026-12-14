import ATL.Complexity.Machine

/-! A synchronous radius-one presentation of a two-way tape. The control
travels with the head, while a write changes the cell it leaves. -/
namespace ATL.Complexity

structure Cell (n a : Nat) where
  symbol : Symbol a
  control : Option (Fin n)
  deriving DecidableEq

abbrev Row (n a : Nat) := Int → Cell n a

variable {n a : Nat}

def Config.row (c : Config n a) : Row n a := fun i =>
  ⟨c.tape i, if i = c.head then some c.control else none⟩

theorem Config.row_control (c : Config n a) (i : Int) (q : Fin n) :
    (c.row i).control = some q ↔ i = c.head ∧ q = c.control := by
  by_cases e : i = c.head <;> simp [row, e, eq_comm]

/-- Every position other than the unique head has an unmarked symbol. -/
def Row.Legal (r : Row n a) : Prop :=
  ∃ h q, ∀ i, (r i).control = if i = h then some q else none

theorem Config.row_legal (c : Config n a) : c.row.Legal := ⟨c.head,c.control,fun _ => rfl⟩

theorem Row.legal_iff (r : Row n a) : r.Legal ↔ ∃ c : Config n a, r = c.row := by
  constructor
  · rintro ⟨h,q,H⟩
    refine ⟨⟨q,h,fun i => (r i).symbol⟩,?_⟩
    funext i
    simp [Config.row, ← H i]
  · rintro ⟨c,rfl⟩
    exact c.row_legal

theorem Config.row_injective {c d : Config n a} (e : c.row = d.row) : c = d := by
  have h : (d.row c.head).control = some c.control := by rw [← e]; simp [row]
  obtain ⟨head,ctrl⟩ := (d.row_control ..).mp h
  have tape : c.tape = d.tape := funext fun i => congrArg Cell.symbol (congrFun e i)
  cases c
  cases d
  simp_all

namespace Machine
variable (M : Machine n a)

/-- Treat a final control as a stationary instruction preserving its symbol. -/
def action (q : Fin n) (s : Symbol a) : Instruction n a :=
  match M.answer q with
  | none => M.transition q s
  | some _ => ⟨q,s,.stay⟩

def written (x : Cell n a) : Symbol a :=
  match x.control with
  | none => x.symbol
  | some q => (M.action q x.symbol).write

def send (x : Cell n a) (dir : Motion) : Option (Fin n) := do
  let q ← x.control
  let cmd := M.action q x.symbol
  if cmd.move = dir then some cmd.target else none

/-- Left priority only resolves conflicting arrivals on malformed rows. -/
def localRule (l m r : Cell n a) : Cell n a :=
  ⟨M.written m, M.send l .right <|> M.send m .stay <|> M.send r .left⟩

def update (r : Row n a) : Row n a := fun i =>
  M.localRule (r (i-1)) (r i) (r (i+1))

private theorem tick_action (c : Config n a) :
    M.tick c =
      let cmd := M.action c.control (c.tape c.head)
      ⟨cmd.target, c.head + cmd.move.offset,
        fun i => if i = c.head then cmd.write else c.tape i⟩ := by
  cases h : M.answer c.control with
  | none => simp [tick, action, h]
  | some b =>
    have t : (fun i => if i = c.head then c.tape c.head else c.tape i) = c.tape := by
      funext i
      split <;> simp_all
    simp [tick, action, h, Motion.offset, t]

private theorem send_row (c : Config n a) (i : Int) (dir : Motion) :
    M.send (c.row i) dir =
      let cmd := M.action c.control (c.tape c.head)
      if i = c.head ∧ cmd.move = dir then some cmd.target else none := by
  by_cases e : i = c.head <;> simp [send, Config.row, e]

theorem update_row (c : Config n a) : M.update c.row = (M.tick c).row := by
  funext i
  rw [tick_action]
  have write : M.written (c.row i) =
      if i = c.head then (M.action c.control (c.tape c.head)).write else c.tape i := by
    by_cases h : i = c.head <;> simp [written, Config.row, h]
  simp only [update, localRule, write, send_row]
  simp only [Config.row, Cell.mk.injEq, true_and]
  cases (M.action c.control (c.tape c.head)).move <;>
    simp [Motion.offset, show i - 1 = c.head ↔ i = c.head + 1 by omega,
      show i + 1 = c.head ↔ i = c.head + -1 by omega] <;> rfl

theorem update_legal {r : Row n a} (h : r.Legal) : (M.update r).Legal := by
  obtain ⟨c,rfl⟩ := (Row.legal_iff r).mp h
  rw [update_row]
  exact Config.row_legal _

def evolution (w : List Bool) : Nat → Row n a
  | 0 => (M.initial w).row
  | t+1 => M.update (evolution w t)

theorem evolution_eq (w : List Bool) (t : Nat) :
    M.evolution w t = (M.run w t).row := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolution, ih, update_row, run]

theorem evolution_legal (w : List Bool) (t : Nat) : (M.evolution w t).Legal := by
  rw [evolution_eq]
  exact Config.row_legal _

theorem update_halted (c : Config n a) {b : Bool} (h : M.answer c.control = some b) :
    M.update c.row = c.row := by rw [update_row, M.tick_halted c h]

end Machine
end ATL.Complexity
