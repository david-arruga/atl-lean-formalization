import ATL.Encoding.ArrivalCommonStrideProduct

/-! Four product calls and two padded binary conversions feed the cell.
Each routing is a fixed involution of the fifteen physical stacks. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Setup
open Stack Op Pipeline.Finite

inductive Job where
  | blocks | span | origin | gap
  deriving Repr, DecidableEq

inductive PC where
  | product (job : Job) (q : Product.PC)
  | convert (first : Bool) (q : Gauge.PC)
  | drain | emit (q : Stride.PC)
  deriving Repr, DecidableEq

def route (j : Job) (s : Bank α) : Bank α :=
  match j with
  | .blocks => { s with menu := s.size, size := s.menu }
  | .span => { s with menu := s.spent, spent := s.menu }
  | .origin => { s with menu := s.hits, hits := s.menu }
  | .gap => s

def pads (first : Bool) (s : Bank α) : Bank α :=
  if first then route .origin s else { s with action := s.right, right := s.action }

def emitBank (s : Bank α) : Bank α :=
  { s with
    menu := s.size, size := s.menu, width := s.spent, spent := s.width,
    left := s.action, action := s.left }

def next : Job → PC
  | .blocks => .product .span .init
  | .span => .product .origin .init
  | .origin => .product .gap .init
  | .gap => .convert true .loop

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .product j .done,_ => (next j,idle)
  | .product j q,h =>
    let z := Product.rule q (route j h)
    (.product j z.1,route j z.2)
  | .convert true .done,_ => (.convert false .loop,idle)
  | .convert false .done,_ => (.drain,idle)
  | .convert f q,h =>
    let z := Gauge.rule .address q (pads f h)
    (.convert f z.1,pads f z.2)
  | .drain,h =>
    if h.hits.isSome then (.drain,{ idle with hits := pop })
    else if h.menu.isSome then (.drain,{ idle with menu := pop })
    else (.emit .setup,idle)
  | .emit q,h =>
    let z := Stride.rule q (emitBank h)
    (.emit z.1,emitBank z.2)

def final : PC → Bool
  | .emit q => Stride.prog.final q
  | _ => false

def prog : Local.Program PC := ⟨rule,final⟩

def mul (j : Job) (x : Local.State Product.PC) : Local.State PC :=
  ⟨.product j x.pc,route j x.data⟩

def conv (f : Bool) (x : Local.State Gauge.PC) : Local.State PC :=
  ⟨.convert f x.pc,pads f x.data⟩

def send (x : Local.State Stride.PC) : Local.State PC :=
  ⟨.emit x.pc,emitBank x.data⟩

theorem mul_step (j : Job) (x : Local.State Product.PC) (h : Product.prog.final x.pc = false) :
    Local.step prog (mul j x) = mul j (Local.step Product.prog x) := by
  obtain ⟨q,d⟩ := x
  cases q <;> cases j <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

theorem conv_step (f : Bool) (x : Local.State Gauge.PC)
    (h : (Gauge.prog .address).final x.pc = false) :
    Local.step prog (conv f x) = conv f (Local.step (Gauge.prog .address) x) := by
  obtain ⟨q,d⟩ := x
  cases q <;> cases f <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

theorem send_step (x : Local.State Stride.PC) :
    Local.step prog (send x) = send (Local.step Stride.prog x) := by
  obtain ⟨q,d⟩ := x
  cases q <;> rfl

theorem send_run (x : Local.State Stride.PC) (t : Nat) :
    Local.run prog t (send x) = send (Local.run Stride.prog t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Local.run,send_step,ih,Local.run]

end ATL.Encoding.Listed.Forward.Common.Restricted.Setup
