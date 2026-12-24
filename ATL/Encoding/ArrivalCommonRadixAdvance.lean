import ATL.Encoding.ArrivalCommonRadixProgram

/-! Reuse the menu and destination phases of Census. No history tape
is needed here because the directory pass advances rather than rewinds.
The base starts at the caller's value, so each profile adds exactly one. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Advance
open Stack Op

def live : Census.PC → Prop
  | .menu _ | .dest | .take | .restore | .next | .fault => True
  | _ => False

def closed : Census.PC → Prop
  | .rewind | .rows | .done => True
  | _ => False

theorem trapped (s : Local.State Census.PC) (h : closed s.pc) (n : Nat) :
    closed (Local.run Census.prog n s).pc := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    apply ih
    obtain ⟨q,d⟩ := s
    cases q <;> try exact False.elim h
    · cases e : d.left.head? <;> simp [Local.step,Census.prog,Census.rule,top,e,closed]
    · cases e : d.pending.head? <;> simp [Local.step,Census.prog,Census.rule,top,e,closed]
    · exact h

def wire (h : Bank (Option Bool)) : Bank (Option Bool) :=
  { uniform none with
    right := h.menu, player := h.right, width := h.left,
    spent := h.spent, action := h.action, usedAction := h.usedAction,
    size := h.hits, bits := h.size }

def ops (o : Bank Op) : Bank Op :=
  { idle with
    menu := o.right, right := o.player, left := o.width,
    spent := o.spent, action := o.action, usedAction := o.usedAction,
    hits := o.size, size := o.bits }

def rule (q : Census.PC) (h : Bank (Option Bool)) :=
  let z := Census.rule q (wire h)
  (z.1,ops z.2)

def prog : Local.Program Census.PC := ⟨rule,fun q => q == .next⟩

structure Context where
  acc : Word
  labels : Nat
  address : Nat
  rows : Nat
  dst : Word

def project (c : Context) (s : Local.State Census.PC) : Local.State Census.PC :=
  ⟨s.pc,{ uniform [] with
    menu := s.data.right, right := s.data.player, left := s.data.width,
    spent := s.data.spent, action := s.data.action, usedAction := s.data.usedAction,
    hits := s.data.size, size := s.data.bits, player := c.acc, usedPlayer := unary c.labels,
    bits := unary c.rows, width := unary c.address, dst := c.dst }⟩

def Active (s : Local.State Census.PC) := live s.pc ∧ s.data.menu = []

theorem link (c : Context) (s : Local.State Census.PC) (h : Active s) (ne : s.pc ≠ .next) :
    Local.step prog (project c s) = project c (Local.step Census.prog s) := by
  obtain ⟨q,d⟩ := s
  cases q <;> try first | exact False.elim h.1 | exact False.elim (ne rfl) | rfl
  case menu j => cases j <;> rfl

theorem active (s : Local.State Census.PC) (h : Active s) (ne : s.pc ≠ .next) :
    Active (Local.step Census.prog s) := by
  obtain ⟨q,d⟩ := s
  have g : d.menu = [] := h.2
  cases q <;> try first | exact False.elim h.1 | exact False.elim (ne rfl)
  case menu j =>
    cases j <;> exact ⟨True.intro,g⟩
  case dest =>
    cases e : d.action.head? <;> simp [Active,Local.step,Census.prog,Census.rule,top,e,live,applyOps,idle,uniform,update,g]
  case take =>
    cases e : d.width.head? <;> cases a : d.right.head? <;>
      simp [Active,Local.step,Census.prog,Census.rule,top,e,a,live,applyOps,idle,uniform,update,g,advance]
  case restore =>
    cases e : d.spent.head? <;> simp [Active,Local.step,Census.prog,Census.rule,top,e,live,applyOps,idle,uniform,update,g]
  case fault => exact h

theorem untilNext (c : Context) (n : Nat) (s : Local.State Census.PC)
    (h : Active s) (e : (Local.run Census.prog n s).pc = .next) :
    Local.run prog n (project c s) = project c (Local.run Census.prog n s) ∧
    ∀ j, prog.final (Local.run prog j (project c s)).pc = true ↔ n ≤ j := by
  induction n generalizing s with
  | zero =>
    have f : prog.final (project c s).pc = true := by change (s.pc == Census.PC.next) = true; change s.pc = .next at e; rw [e]; rfl
    exact ⟨rfl,fun j => by rw [Local.fixed prog f,f]; simp⟩
  | succ n ih =>
    have ne : s.pc ≠ .next := by
      intro eq
      have g : closed (Local.step Census.prog s).pc := by
        obtain ⟨q,d⟩ := s
        change q = .next at eq
        subst q
        have z : d.menu = [] := h.2
        simp [Local.step,Census.prog,Census.rule,top,z,closed]
      have a := trapped _ g n
      rw [Local.run] at e
      rw [e] at a
      exact a
    have a := ih _ (active s h ne) e
    rw [Local.run,link c s h ne]
    refine ⟨a.1,?_⟩
    intro j
    cases j with
    | zero =>
      change (s.pc == Census.PC.next) = true ↔ _
      simp [ne]
    | succ j =>
      rw [Local.run,link c s h ne,a.2,Nat.succ_le_succ_iff]

end ATL.Encoding.Listed.Forward.Common.Restricted.Advance
