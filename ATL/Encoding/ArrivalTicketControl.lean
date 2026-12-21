import ATL.Encoding.ArrivalTicketValue

/-! Framing control. Read a payload length and copy exactly that many
bits. Copy the address while reversing it, then increment on return. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open Stack Op

inductive PC where
  | header | payload | write | carry | restore | turn | done | fault
  deriving Repr, DecidableEq

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .header,h =>
    match h.right,h.size with
    | none,none => (.turn,idle)
    | some true,_ => (.header,{ idle with size := push true, right := pop, out := push true })
    | some false,_ => (.payload,{ idle with right := pop, out := push false })
    | _,_ => (.fault,idle)
  | .payload,h =>
    match h.size,h.right with
    | none,_ => (.write,idle)
    | some _,some b => (.payload,{ idle with size := pop, right := pop, out := push b })
    | _,_ => (.fault,idle)
  | .write,h =>
    match h.width with
    | none => (.carry,idle)
    | some b => (.write,{ idle with width := pop, spent := push b, out := push b })
  | .carry,h =>
    match h.spent with
    | none => (.header,{ idle with width := push true })
    | some false => (.restore,{ idle with spent := pop, width := push true })
    | some true => (.carry,{ idle with spent := pop, width := push false })
  | .restore,h =>
    match h.spent with
    | none => (.header,idle)
    | some b => (.restore,{ idle with spent := pop, width := push b })
  | .turn,h =>
    match h.out with
    | none => (.done,idle)
    | some b => (.turn,{ idle with out := pop, right := push b })
  | .done,_ => (.done,idle)
  | .fault,_ => (.fault,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def st (pc : PC) (r o c d : Word) (n : Nat) : Local.State PC :=
  ⟨pc,{ uniform [] with
    right := r, out := o, width := c, spent := d, size := unary n }⟩

def boot (r c : Word) := st .header r [] c [] 0

def done (r c : Word) := st .done r [] c [] 0

end ATL.Encoding.Listed.Forward.Ticket
