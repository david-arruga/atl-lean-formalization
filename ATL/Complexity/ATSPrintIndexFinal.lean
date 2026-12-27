import ATL.Complexity.ATSPrintIndexTables
import ATL.Complexity.ATSPrintIndexCost
import ATL.Complexity.ATSPrintIndexQueries
import ATL.Complexity.ATSPrintIndexHeader

/-! A fixed finite stack program per reduction, starting from the
retained rows, unary dimensions, mask width, depth and root position.
The parameter values determine the initial stacks, never the control
table. All six writers share the same logical output stack. -/
namespace ATL.Complexity.ATSPrintIndex.Final
open Encoding ATSStack Join

abbrev TablePins := Prefix.Track (Frame.Track (Prefix.Track
  (Frame.Track (Frame.Track (Frame.Track K)))))
abbrev TableCPU := Prefix.Control (Frame.Mode (Prefix.Control
  (Frame.Mode (Frame.Mode (Frame.Mode Q)))))
abbrev Tracks := ((((Syntax.Pin ⊕ TablePins) ⊕ K) ⊕ Header.Pin) ⊕ Header.Pin) ⊕ Header.Pin
abbrev CPU := ((((Syntax.Ctrl ⊕ TableCPU) ⊕ Q) ⊕ Header.Label) ⊕ Header.Label) ⊕ Header.Label

instance pinsEq : DecidableEq TablePins := inferInstance
instance prefixEq : DecidableEq ((Syntax.Pin ⊕ TablePins) ⊕ K) := inferInstance
instance allEq : DecidableEq Tracks := inferInstance

def dst : Tracks := .inr .out

def machine (seq : Bool) : Program CPU Tracks Bool :=
  let a := chain (Syntax.printer seq) tableProgram Syntax.syntaxPorts.dst tablePorts.dst
  let b := chain a program (.inr tablePorts.dst) ports.dst
  let c := chain b Header.printer (.inr ports.dst) .out
  let d := chain c Header.printer (.inr .out) .out
  chain d Header.printer (.inr .out) .out

variable {k p N : Nat}

def prepare (root : Fin N) (f : Fin N → Listed.Row k p N) (steps : Nat) : Stacks Tracks Bool :=
  let query := Syntax.syntaxPorts.load (Syntax.syntaxBase (k-1)) (unary steps) []
  let directory := tablePorts.load (tableBase N) (tableInput f) []
  let start := ports.load (saved N) (number root) []
  let a := banks Syntax.syntaxPorts.dst query directory
  let b := banks (.inr tablePorts.dst) a start
  let c := banks (.inr ports.dst) b (Header.bank N)
  let d := banks (.inr Header.Pin.out) c (Header.bank p)
  banks (.inr Header.Pin.out) d (Header.bank k)

def output (k p : Nat) (root : Fin N) (body query : Word) :=
  putHeader k [] ++ (putHeader p [] ++ (putHeader N [] ++
    ((Listed.Field.dest N).bits root ++ (body ++ query))))

theorem assemble (seq : Bool) (root : Fin N) (f : Fin N → Listed.Row k p N)
    (steps d : Nat) (body query : Word) (qcost : Nat)
    (syntax_ok : Frame.Writes (Syntax.printer seq) Syntax.syntaxPorts
      (Syntax.syntaxBase (k-1)) (unary steps) query qcost)
    (table_ok : Frame.Writes tableProgram tablePorts (tableBase N)
      (tableInput f) body (tableTime k p N N d))
    (lim : qcost ≤ (steps+1)*(6*k+120)) :
    Push (machine seq) dst (prepare root f steps) (output k p root body query)
      (cost k p N d steps) := by
  have a := (of_writes syntax_ok).trans (of_writes table_ok)
  have b := a.trans (of_writes (address root))
  have c := b.trans (Header.write N)
  have e := c.trans (Header.write p)
  exact (e.trans (Header.write k)).mono (by unfold cost; omega)

end ATL.Complexity.ATSPrintIndex.Final
