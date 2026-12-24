import ATL.Encoding.ArrivalCommonRadixDirectoryRun

/-! Enter with a single promised word. Pilot parses the signature and
skips the starting point. Census counts and restores the entire directory.
Gauge computes the address width from that count. The last permutation
lets Driver read the restored rows without an uncharged tape copy. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Extract
open Stack Op Pipeline.Finite

inductive PC where
  | header (q : Pilot.PC)
  | point | pair | states | duplicate
  | census (q : Census.PC)
  | width (q : Gauge.PC)
  | erase | seed
  | directory (q : Driver.PC)
  | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.point,.pair,.states,.duplicate,.erase,.seed,.done] ++
    Cover.all.map PC.header ++ Cover.all.map PC.census ++
    Cover.all.map PC.width ++ Cover.all.map PC.directory,by
    intro q
    cases q with
    | directory j => exact List.mem_append_right _ (unary_mem PC.directory j)
    | width j => exact List.mem_append_left _ (List.mem_append_right _ (unary_mem PC.width j))
    | census j =>
      apply List.mem_append_left
      exact List.mem_append_left _ (List.mem_append_right _ (unary_mem PC.census j))
    | header j =>
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_append_left _ (List.mem_append_right _ (unary_mem PC.header j))
    | _ => simp⟩

def place (h : Bank α) :=
  { h with
    menu := h.player, player := h.right, right := h.menu,
    left := h.hits, hits := h.width, width := h.left }

def view (h : Bank α) :=
  { h with
    player := h.menu, right := h.player, menu := h.right,
    hits := h.left, width := h.hits, left := h.width }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .header q,h =>
    if Pilot.prog.final q then (.point,idle) else
      let z := Pilot.rule q h
      (.header z.1,z.2)
  | .point,h =>
    if h.left.isSome then (.point,{ idle with left := pop })
    else (.pair,idle)
  | .pair,h =>
    if h.out.isSome then (.pair,{ idle with out := pop })
    else (.states,idle)
  | .states,h =>
    if h.bits.isSome then (.states,{ idle with bits := pop })
    else (.duplicate,idle)
  | .duplicate,h =>
    if h.dst.isSome then (.duplicate,{ idle with dst := pop })
    else (.census .next,idle)
  | .census q,h =>
    if Census.prog.final q then (.width .skip,idle) else
      let z := Census.rule q h
      (.census z.1,z.2)
  | .width q,h =>
    if (Gauge.prog .source).final q then (.erase,idle) else
      let z := Gauge.rule .source q (Prime.upper h)
      (.width z.1,Prime.upper z.2)
  | .erase,h =>
    if h.bits.isSome then (.erase,{ idle with bits := pop })
    else (.seed,idle)
  | .seed,h =>
    if h.menu.isSome then (.seed,{ idle with menu := pop, bits := push true, size := push true })
    else (.directory .start,idle)
  | .directory q,h =>
    if Driver.prog.final q then (.done,idle) else
      let z := Driver.rule q (view h)
      (.directory z.1,place z.2)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩
def header (x : Local.State Pilot.PC) : Local.State PC := ⟨.header x.pc,x.data⟩
def census (x : Local.State Census.PC) : Local.State PC := ⟨.census x.pc,x.data⟩
def width (x : Local.State Gauge.PC) : Local.State PC := ⟨.width x.pc,Prime.upper x.data⟩
def directory (x : Local.State Driver.PC) : Local.State PC := ⟨.directory x.pc,place x.data⟩
def boot (w : Word) := header (Pilot.boot w)

theorem headerStep (x : Local.State Pilot.PC) (h : Pilot.prog.final x.pc = false) :
    Local.step prog (header x) = header (Local.step Pilot.prog x) := by
  simp only [Local.step,header,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

theorem censusStep (x : Local.State Census.PC) (h : Census.prog.final x.pc = false) :
    Local.step prog (census x) = census (Local.step Census.prog x) := by
  simp only [Local.step,census,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

theorem widthStep (x : Local.State Gauge.PC) (h : (Gauge.prog .source).final x.pc = false) :
    Local.step prog (width x) = width (Local.step (Gauge.prog .source) x) := by
  simp only [Local.step,width,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

theorem directoryStep (x : Local.State Driver.PC) (h : Driver.prog.final x.pc = false) :
    Local.step prog (directory x) = directory (Local.step Driver.prog x) := by
  simp only [Local.step,directory,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Extract
