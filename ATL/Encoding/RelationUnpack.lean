import ATL.Encoding.RelationStreamClock

/-! The validator places the last emitted bit under the head. Move
each bit exactly once to expose the header. Reverse the four fields
of the explicit game after the forward pass. -/
namespace ATL.Encoding.Listed.Relation.VM.Unpack
open Forward Stack

inductive PC where
  | input | scan (p : Streams.PC) | labels | menus | dest | point | done
  deriving DecidableEq, Repr

def rule (p : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  match p with
  | .input => match h.menu with
    | some b => (p,{idle with menu := .pop,right := .push b})
    | none => (.scan (.boot .players),idle)
  | .scan q =>
    if Streams.prog.final q then (.labels,idle) else
      let z := Streams.rule q h
      (.scan z.1,z.2)
  | .labels => match h.size with
    | some b => (p,{idle with size := .pop,action := .push b})
    | none => (.menus,idle)
  | .menus => match h.out with
    | some b => (p,{idle with out := .pop,usedAction := .push b})
    | none => (.dest,idle)
  | .dest => match h.pending with
    | some b => (p,{idle with pending := .pop,hits := .push b})
    | none => (.point,idle)
  | .point => match h.left with
    | some b => (p,{idle with left := .pop,spent := .push b})
    | none => (.done,idle)
  | .done => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

def launch (u w : Word) : Local.State PC := ⟨.input,{uniform [] with menu := u,right := w}⟩

def embed (s : Local.State Streams.PC) : Local.State PC := ⟨.scan s.pc,s.data⟩

theorem flip (u w : Word) :
    Local.run prog (u.length+1) (launch u w) = embed (Streams.start (u.reverse ++ w)) := by
  induction u generalizing w with
  | nil => rfl
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact ih (b::w)

theorem link (s : Local.State Streams.PC) (h : Streams.prog.final s.pc = false) :
    Local.step prog (embed s) = embed (Local.step Streams.prog s) := by
  simp only [Local.step,prog,rule,embed,h,Bool.false_eq_true,if_false]
  rfl

variable (x : Bare.Game)

def stage (p : PC) (l m d a f g h j : Word) : Local.State PC :=
  ⟨p,{uniform [] with
    player := unary x.players.val, usedPlayer := unary x.atoms.val, bits := unary x.states.val
    width := unary (indexWidth x.states.val), dst := unary (indexWidth x.states.val)
    size := l, out := m, pending := d, left := a, action := f, usedAction := g, hits := h, spent := j}⟩

def point := putIndex x.start []
def entry := stage x .labels (Streams.labels x).reverse (Streams.menus x).reverse
    (Streams.destinations x).reverse (point x).reverse [] [] [] []
def startTime := ((Bare.bits x).length+1) + Streams.time x + 1

theorem enter :
    Local.run prog (startTime x) (launch (Bare.bits x).reverse []) = entry x := by
  have g := flip (Bare.bits x).reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at g
  have f := Local.segment _ prog _ link (Streams.first x [])
  rw [List.append_nil] at f
  rw [startTime,Local.add _ _ 1,Local.add,g,f]
  rfl

end ATL.Encoding.Listed.Relation.VM.Unpack
