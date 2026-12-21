import ATL.Encoding.ArrivalTapeDirectory
import ATL.Encoding.GameCost

/-! A serialized temporary row, including skip costs on every pass.
The sum below measures selected events across validation and emission. -/
namespace ATL.Encoding.Listed.Forward.Tape
open Slices Wire.Pull.Header

def assemble (y : Input) : (Word × Tags.Work) × Nat × Nat :=
  let u := capacity y
  let i : Fin u.val := ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  let r := directory u.val (build y.keys.val) y.rows
  let d := r.block
  let bits := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val y.rows ++ d.out.bits ++ y.query
  ((bits,⟨d.out.cells,d.out.reads,d.digits,d.next.visits⟩),r.written,r.visits)

theorem assemble_eq (y : Input) : (assemble y).1 = Tags.assemble y := by
  have h := same (capacity y).val y.keys.val y.rows (Nat.le_refl _)
  simp only [assemble,Tags.assemble,h]

def report (w : Word) : (Option Word × Tags.Work) × Nat × Nat :=
  match parse w with
  | none => ((none,⟨0,0,0,0⟩),0,0)
  | some y =>
    let r := assemble y
    ((some r.1.1,r.1.2),r.2)

theorem erase (w : Word) : (report w).1 = Tags.report w := by
  rw [report,Tags.report]
  cases parse w <;> simp only [assemble_eq]

theorem bounds (w : Word) :
    (report w).2.1 ≤ 4*w.length^2 ∧ (report w).2.2 ≤ 6*w.length^3 := by
  rw [report,parse_eq]
  cases h : decodeGame w with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some x =>
    rw [(decodeGame_iff ..).mp h]
    exact valid x

theorem output (w : Word) :
    (report w).1.1 = Shared.write w ∧
    (((report w).1.1.bind Shared.decode).map Shared.expand = (decodeGame w).map Forward.output) := by
  rw [erase]
  exact ⟨(Tags.output w).1,(Tags.output w).2.2⟩

def events (w : Word) : Nat :=
  let r := report w
  let t := r.1.2
  (GameCost.scan w).2 + t.generatedBits + t.inspectedBits + t.tagBits + t.carryVisits +
    r.2.1 + r.2.2 + (r.1.1.getD []).length

theorem combined (w : Word) : events w ≤ 25*(w.length+1)^3 := by
  have out : ((Tags.report w).1.getD []).length ≤ 9*w.length^3 := by
    cases e : (Tags.report w).1 with
    | none => exact Nat.zero_le _
    | some v => exact (Tags.output w).2.1 v e
  have a := (GameCost.validation w).2
  obtain ⟨b,c,d,e⟩ := Tags.limits w
  obtain ⟨f,g⟩ := bounds w
  have p := Nat.pow_le_pow_left (Nat.le_succ w.length) 3
  have j := Nat.pow_le_pow_right (Nat.succ_pos w.length) (show 1 ≤ 3 by decide)
  rw [Nat.pow_one] at j
  have i := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ w.length) 2)
    (Nat.pow_le_pow_right (Nat.succ_pos w.length) (show 2 ≤ 3 by decide))
  simp only [Nat.succ_eq_add_one] at p i j
  simp only [events,erase]
  omega

end ATL.Encoding.Listed.Forward.Tape
