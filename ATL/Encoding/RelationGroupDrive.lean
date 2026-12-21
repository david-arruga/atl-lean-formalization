import ATL.Encoding.RelationCopies

/-! The driver only routes existing tapes, reads the current cell of
the remaining menus and creates constant blank or singleton tapes.
The profile and destination streams never occur in finite control. -/
namespace ATL.Encoding.Listed.Relation.VM.Rows
open Forward Physical

def blank := Stack.uniform (place [])

inductive State where
  | row (m l d o : Tape)
  | cut (d o : Tape) (s : Local.System Cut.PC)
  | gen (m l d o : Tape) (s : Local.System Layer.PC)
  | copy (m l d o : Tape) (s : Local.System Copies.PC)
  | gather (l : Tape) (s : Local.System Gather.PC)
  | done (m d o : Tape)

def tick : State → State
  | .row m l d o =>
    if (Physical.scan l).isSome then
      .cut d o ⟨.fetch .pick,{blank with menu := m,left := l}⟩
    else .done m d o
  | .cut d o s =>
    if Local.stopped Cut.prog s.phase then
      .gen s.tapes.menu s.tapes.left d o
        ⟨.fetch .next,{blank with menu := s.tapes.right,right := place [false]}⟩
    else .cut d o (Local.pulse Cut.prog s)
  | .gen m l d o s =>
    if Local.stopped Layer.prog s.phase then
      .copy m l d o ⟨.fetch .reverse,{blank with right := s.tapes.right}⟩
    else .gen m l d o (Local.pulse Layer.prog s)
  | .copy m l d o s =>
    if Local.stopped Copies.prog s.phase then
      .gather l ⟨.fetch .outer,{blank with
        menu := m,left := s.tapes.left
        right := s.tapes.right,dst := d,out := o}⟩
    else .copy m l d o (Local.pulse Copies.prog s)
  | .gather l s =>
    if Local.stopped Gather.prog s.phase then
      .row s.tapes.menu l s.tapes.dst s.tapes.out
    else .gather l (Local.pulse Gather.prog s)
  | .done m d o => .done m d o

def stopped : State → Bool
  | .done .. => true
  | _ => false

def machine : Driver State := ⟨tick,stopped⟩

theorem next {x y : State} {n : Nat} (h : stopped x = false)
    (g : machine.First (tick x) n y) : machine.First x (n+1) y := by
  refine ⟨g.eq,g.stop,?_⟩
  intro i hi
  cases i with
  | zero => exact h
  | succ i => exact g.live i (Nat.lt_of_succ_lt_succ hi)

variable (m l d o : Tape)

theorem cutLink (s : Local.System Cut.PC) (h : (Driver.localTape Cut.prog).stopped s = false) :
    machine.tick (.cut d o s) = .cut d o ((Driver.localTape Cut.prog).tick s) := by
  change Local.stopped Cut.prog s.phase = false at h
  simp only [machine]
  rw [tick,h,if_neg (by decide)]
  rfl

theorem genLink (s : Local.System Layer.PC) (h : (Driver.localTape Layer.prog).stopped s = false) :
    machine.tick (.gen m l d o s) = .gen m l d o ((Driver.localTape Layer.prog).tick s) := by
  change Local.stopped Layer.prog s.phase = false at h
  simp only [machine]
  rw [tick,h,if_neg (by decide)]
  rfl

theorem copyLink (s : Local.System Copies.PC) (h : (Driver.localTape Copies.prog).stopped s = false) :
    machine.tick (.copy m l d o s) = .copy m l d o ((Driver.localTape Copies.prog).tick s) := by
  change Local.stopped Copies.prog s.phase = false at h
  simp only [machine]
  rw [tick,h,if_neg (by decide)]
  rfl

theorem gatherLink (s : Local.System Gather.PC)
    (h : (Driver.localTape Gather.prog).stopped s = false) :
    machine.tick (.gather l s) = .gather l ((Driver.localTape Gather.prog).tick s) := by
  change Local.stopped Gather.prog s.phase = false at h
  simp only [machine]
  rw [tick,h,if_neg (by decide)]
  rfl

end ATL.Encoding.Listed.Relation.VM.Rows
