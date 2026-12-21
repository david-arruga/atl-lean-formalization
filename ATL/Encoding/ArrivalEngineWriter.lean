import ATL.Encoding.ArrivalEngineTicks

/-! One guarded call on the original bits. No header values or outputs
are supplied by the guard. The early stop avoids doing idle work. -/
namespace ATL.Encoding.Listed.Forward.Engine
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
    execute (budget (encodeGame x).length) (boot (encodeGame x)) = target x := by
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (aggregate x)
  rw [agrees,e,add,(execution x).1,fixed (by rfl)]

def write (w : Word) : Option Word := do
  guard (GameCost.answer (GameCost.scan w))
  let z := execute (budget w.length) (boot w)
  guard (z.pc == .done)
  some z.store.aux.input

theorem same (w : Word) : write w = Shared.write w := by
  rw [write,(GameCost.validation w).1,← (Tape.output w).1,Tape.report,Slices.parse_eq]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    rw [(decodeGame_iff ..).mp h,sufficient]
    rfl

theorem rejection (w : Word) : write w = none ↔ decodeGame w = none := by
  rw [same,← Feed.same,Feed.rejection]

end ATL.Encoding.Listed.Forward.Engine
