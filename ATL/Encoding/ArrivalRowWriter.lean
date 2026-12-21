import ATL.Encoding.ArrivalRowBatch

/-! Executable shared translation. Its clock covers the dictionary
calls only. Validation, splitting and final assembly remain functional. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Slices Tags Wire.Pull.Header

def assemble (n : Nat) (y : Input) : Option (Word × Nat) :=
  let u := capacity y
  let i : Fin u.val := ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  let before := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val y.rows
  (drive n y.rows (field u.val (build y.keys.val)) (Stack.unary (indexWidth u.val)) []).map
    fun d => (before ++ d.1.reverse ++ y.query,d.2.2)

def report (n : Nat) (w : Word) := (Slices.parse w).bind (assemble n)

theorem valid_report (n : Nat) (x : GameInput) :
    let u := (capacity (view x)).val
    let t := elapsed u x.states.val (parts x)
    assemble n (view x) =
      if t ≤ n then some ((Tape.assemble (view x)).1.1,n-t) else none := by
  have e := exact_batch n (capacity (view x)).val x.states.val (parts x) _ []
    (Nat.le_refl _) (Ticket.initial (Ticket.start x))
  simp only [assemble,Tape.assemble,view] at e ⊢
  rw [e]
  by_cases h : elapsed (capacity (view x)).val x.states.val (parts x) ≤ n <;>
    simp only [view] at h <;> simp [h,MenuControl.push]

theorem threshold (n : Nat) (w : Word) :
    report n w = if ticks w ≤ n then (Shared.write w).map (fun v => (v,n-ticks w)) else none := by
  rw [report,ticks,← (Tape.output w).1,Tape.report,Slices.parse_eq]
  cases decodeGame w with
  | none => simp
  | some x => exact valid_report n x

def write (w : Word) := (report (budget w.length) w).map Prod.fst

theorem same (w : Word) : write w = Shared.write w := by
  rw [write,threshold,if_pos (bounds w).2]
  cases Shared.write w <;> rfl

end ATL.Encoding.Listed.Forward.RowMachine
