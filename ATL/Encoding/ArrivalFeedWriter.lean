import ATL.Encoding.ArrivalFeedInput

/-! The external caller validates and determines capacity with the
slice parser. The continuous pass takes only the original row suffix,
signature, size information and the initial binary register. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices

def execute : Nat → State → State
  | 0,x => x
  | n+1,x => if x.pc == .done then x else execute n (step x)

theorem agrees (n : Nat) (x : State) : execute n x = run n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [execute]
    split
    · exact (fixed (eq_of_beq (by assumption)) _).symm
    · rw [run,ih]

theorem sufficient (x : GameInput) :
    execute (budget (encodeGame x).length) (start x) = target x := by
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (aggregate x)
  rw [agrees,e,add,(execution x).1,fixed (by rfl)]

def collect (y : Input) (z : State) :=
  let u := capacity y
  let i : Fin u.val := ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  let refs := (List.finRange y.keys.val).flatMap (Field.dest y.keys.val).bits ++ z.aux.refs.reverse
  Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ refs ++ z.data.result.reverse ++ z.aux.input

def process (w : Word) (y : Input) :=
  let k := y.players.val
  let p := y.atoms.val
  let q := y.keys.val
  let z := execute (budget w.length) (boot k p q (capacity y).val (w.drop (headerSize k p q)))
  if z.pc == .done then some (collect y z) else none

def write (w : Word) := (Slices.parse w).bind (process w)

theorem collected (x : GameInput) :
    collect (view x) (target x) = (Tape.assemble (view x)).1.1 := by
  simp only [collect,target,finalState,st,aux,MenuControl.push,List.append_nil,
    List.reverse_reverse,Tape.assemble,view,references]

theorem ok (x : GameInput) :
    process (encodeGame x) (view x) = some (Tape.assemble (view x)).1.1 := by
  change (if (execute _ (start x)).pc == PC.done then
    some (collect (view x) (execute _ (start x))) else none) = _
  rw [sufficient,collected]
  rfl

theorem same (w : Word) : write w = Shared.write w := by
  rw [write,← (Tape.output w).1,Tape.report,Slices.parse_eq]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    rw [(decodeGame_iff ..).mp h]
    exact ok x

end ATL.Encoding.Listed.Forward.Feed
