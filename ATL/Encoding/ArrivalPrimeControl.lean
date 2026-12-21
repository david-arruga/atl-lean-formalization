import ATL.Encoding.ArrivalLocalSegment

/-! Four subroutines on the same fifteen stacks. Each permutation
acts on visible symbols and commands alone. The target width is kept
on the hits stack while the initial binary address is being built. -/
namespace ATL.Encoding.Listed.Forward.Prime
open Stack

inductive PC where
  | source (q : Gauge.PC)
  | count (q : Census.PC)
  | target (q : Gauge.PC)
  | address (q : Gauge.PC)
  | done
  deriving Repr, DecidableEq

def upper (h : Bank α) :=
  { h with
    menu := h.bits, bits := h.menu, width := h.hits, hits := h.width,
    dst := h.action, action := h.dst }

def lower (h : Bank α) := { h with width := h.size, size := h.width }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .source q,h =>
    if (Gauge.prog .source).final q then (.count .next,idle) else
      let z := Gauge.rule .source q h
      (.source z.1,z.2)
  | .count q,h =>
    if Census.prog.final q then (.target .skip,idle) else
      let z := Census.rule q h
      (.count z.1,z.2)
  | .target q,h =>
    if (Gauge.prog .target).final q then (.address .loop,idle) else
      let z := Gauge.rule .target q (upper h)
      (.target z.1,upper z.2)
  | .address q,h =>
    if (Gauge.prog .address).final q then (.done,idle) else
      let z := Gauge.rule .address q (lower h)
      (.address z.1,lower z.2)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def source (x : Local.State Gauge.PC) : Local.State PC := ⟨.source x.pc,x.data⟩

def count (x : Local.State Census.PC) : Local.State PC := ⟨.count x.pc,x.data⟩

def target (x : Local.State Gauge.PC) : Local.State PC := ⟨.target x.pc,upper x.data⟩

def address (x : Local.State Gauge.PC) : Local.State PC := ⟨.address x.pc,lower x.data⟩

end ATL.Encoding.Listed.Forward.Prime
