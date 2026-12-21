import ATL.Encoding.ArrivalBarePilot
import ATL.Encoding.RelationLabelWriter

/-! A projection of the explicit row reader. Stop before the dictionary
translation and retain separate streams for labels, menus and destinations.
The Pilot header fields stay on their original tapes. -/
namespace ATL.Encoding.Listed.Relation.VM.Streams
open Forward Stack

inductive PC where
  | boot (q : Pilot.PC)
  | clear
  | next
  | scan (q : Feed.PC)
  | done
  deriving DecidableEq, Repr

def aux (h : Bank (Option Bool)) : Feed.Aux (Option Bool) :=
  ⟨h.right,h.pending,none,h.usedPlayer,h.player,h.width,h.spent,h.action,h.usedAction,h.hits⟩

def issue (a : Feed.Aux Op) (d : RowMachine.Deck Op) : Bank Op :=
  {idle with
    right := a.input, pending := a.refs, usedPlayer := a.mask, player := a.agents
    width := a.width, spent := a.used, action := a.product, usedAction := a.temp
    hits := a.acc, size := d.result, out := d.core.menu}

def rule (p : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  match p with
  | .boot q =>
    if Pilot.prog.final q then (.clear,idle) else
      let z := Pilot.rule q h
      (.boot z.1,z.2)
  | .clear => if h.out.isSome then (.clear,{idle with out := .pop}) else (.next,idle)
  | .next =>
    if h.menu.isSome then (.scan .labels,{idle with menu := .pop}) else (.done,idle)
  | .scan q =>
    if q == .dest && h.action.isNone then (.next,idle) else
      let z := Feed.rule q (aux h) (RowMachine.read (Feed.st .next [] [] [] [] [] [] 0 0 0 0 0 0 0 0).data)
      (.scan z.1,issue z.2.1 z.2.2)
  | .done => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

structure Saved where
  point : Word
  states : Word
  width : Word
  rows : Word

def frame (s : Saved) (x : Feed.State) : Local.State PC :=
  ⟨.scan x.pc,{uniform ([] : Word) with
    left := s.point, bits := s.states, dst := s.width, menu := s.rows
    right := x.aux.input, pending := x.aux.refs
    usedPlayer := x.aux.mask, player := x.aux.agents
    width := x.aux.width, spent := x.aux.used, action := x.aux.product
    usedAction := x.aux.temp, hits := x.aux.acc
    size := x.data.result, out := x.data.core.menu}⟩

/-- With the old row counter empty, control cannot return from the
dictionary to an active row. This isolates the prefix we reuse. -/
def late : Feed.PC → Bool
  | .invoke _ | .next | .fault | .done => true
  | _ => false

theorem closed (x : Feed.State) (h : x.aux.rows = []) (a : late x.pc) :
    (Feed.step x).aux.rows = [] ∧ late (Feed.step x).pc := by
  obtain ⟨p,b,d⟩ := x
  change b.rows = [] at h
  change late p = true at a
  cases p <;> try contradiction
  case invoke q =>
    by_cases g : q = .done
    · subst q; exact ⟨h,rfl⟩
    · simp [Feed.step,Feed.rule,g,Feed.applyAux,Feed.idleAux,late,update,h]
  case next =>
    simp [Feed.step,Feed.rule,Feed.topAux,h,Feed.applyAux,Feed.idleAux,late,update]
  all_goals exact ⟨h,rfl⟩

theorem inaccessible (x : Feed.State) (h : x.aux.rows = []) (a : late x.pc) (n : Nat) :
    late (Feed.run n x).pc := by
  induction n generalizing x with
  | zero => exact a
  | succ n ih => exact ih _ (closed x h a).1 (closed x h a).2

def blank := RowMachine.read (Feed.st .next [] [] [] [] [] [] 0 0 0 0 0 0 0 0).data

theorem independent (q : Feed.PC) (h : Feed.Aux (Option Bool)) (d : RowMachine.Deck (Option Bool))
    (ok : late q = false) :
    Feed.rule q h d = Feed.rule q h blank ∧ (Feed.rule q h d).2.1.rows = .keep := by
  cases q <;> try contradiction
  all_goals simp only [Feed.rule]; split <;> exact ⟨trivial,rfl⟩

theorem active (x : Feed.State) (b : late (Feed.step x).pc = false) :
    (x.pc == .dest && x.aux.product.head?.isNone) = false := by
  cases e : x.pc <;> try rfl
  cases f : x.aux.product <;> simp [Feed.step,e,Feed.rule,Feed.topAux,f,late] at *

theorem commute (s : Saved) (x : Feed.State) (h : x.aux.rows = [])
    (a : late x.pc = false) (b : late (Feed.step x).pc = false) :
    (Feed.step x).aux.rows = [] ∧ Local.step prog (frame s x) = frame s (Feed.step x) := by
  obtain ⟨e,g⟩ := independent x.pc (Feed.topAux x.aux) (RowMachine.read x.data) a
  constructor
  · simp only [Feed.step,Feed.applyAux,g,update,h]
  · have u : aux (top (frame s x).data) = Feed.topAux x.aux := by
      simp only [frame,aux,top,Feed.topAux,h,List.head?_nil]
    have v : (x.pc == .dest && (top (frame s x).data).action.isNone) = false := active x b
    change (let z := rule (.scan x.pc) (top (frame s x).data)
            (⟨z.1,applyOps (frame s x).data z.2⟩ : Local.State PC)) = _
    simp only [rule,v,Bool.false_eq_true,if_false,u,Feed.step,e]
    rfl

theorem project (s : Saved) (x : Feed.State) (h : x.aux.rows = []) (n : Nat)
    (b : late (Feed.run n x).pc = false) :
    Local.run prog n (frame s x) = frame s (Feed.run n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have a : late x.pc = false := by
      cases e : late x.pc with
      | false => rfl
      | true => have g := inaccessible x h e (n+1); rw [b] at g; contradiction
    have j : (Feed.step x).aux.rows = [] := by
      have g := (independent x.pc (Feed.topAux x.aux) (RowMachine.read x.data) a).2
      simp only [Feed.step,Feed.applyAux,g,update,h]
    have v : late (Feed.step x).pc = false := by
      cases e : late (Feed.step x).pc with
      | false => rfl
      | true => have g := inaccessible _ j e n; rw [Feed.run] at b; rw [b] at g; contradiction
    rw [Local.run,(commute s x h a v).2,Feed.run,ih _ j b]

end ATL.Encoding.Listed.Relation.VM.Streams
