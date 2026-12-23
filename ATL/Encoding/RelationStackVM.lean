import ATL.Encoding.RelationStackBank
import ATL.Encoding.RelationVMSource

/-! A concrete single-tape evaluator for the comparison program.
The input here is generated postfix code, not the original pair word. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity Forward VM

def pcCode : Numbering VM.PC 18 where
  encode
    | .fetch => 0
    | .tag => 1
    | .tag2 => 2
    | .tag3 => 3
    | .lit => 4
    | .gate => 5
    | .pop false false => 6
    | .pop false true => 7
    | .pop true false => 8
    | .pop true true => 9
    | .push false => 10
    | .push true => 11
    | .seek => 12
    | .restore => 13
    | .erase => 14
    | .reverse => 15
    | .done => 16
    | .fault => 17
  decode i := match i.val with
    | 0 => .fetch
    | 1 => .tag
    | 2 => .tag2
    | 3 => .tag3
    | 4 => .lit
    | 5 => .gate
    | 6 => .pop false false
    | 7 => .pop false true
    | 8 => .pop true false
    | 9 => .pop true true
    | 10 => .push false
    | 11 => .push true
    | 12 => .seek
    | 13 => .restore
    | 14 => .erase
    | 15 => .reverse
    | 16 => .done
    | _ => .fault
  decode_encode p := by
    cases p <;> first | rfl | (rename_i b; cases b <;> first | rfl | (rename_i a; cases a <;> rfl))
  encode_decode i := by
    revert i
    decide

def bit (s : Stack.Bank (Option Bool)) := s.bits.getD false

def evaluator := compile VM.prog bit .fetch pcCode

def clock (z : Instance) (back : Bool) :=
  DoubleSweep.cost (VM.code z back).length (VM.steps z back + 1)

theorem evaluate (z : Instance) (back : Bool) :
    evaluator.FirstHalt (VM.code z back) (clock z back) (VM.decision z back) := by
  let X := table (lhs z) (Relation.selected z)
  let Y := table (rhs z) (Relation.selected z)
  have f := VM.physical X Y back z.left.start z.point
  have path := Driver.localFirst VM.prog ⟨f.1,f.2.1⟩
  have e := first_halt VM.prog bit .fetch pcCode (w := VM.code z back)
    (t := 2*VM.steps z back) path
  rw [show 2*VM.steps z back / 2 = VM.steps z back by omega] at e
  exact e

theorem clock_le (z : Instance) (back : Bool) (K : Nat) (cap : z.left.players.val ≤ K) :
    clock z back ≤ 3 * (VM.budget (VM.scale K (pair.bits z).length) + 1)^2 := by
  obtain ⟨a,b⟩ := VM.sizes z back K cap
  rw [clock,DoubleSweep.cost,Nat.pow_two,← Nat.mul_assoc,Nat.mul_comm 3,Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem correct (z : Instance) (back : Bool) (ok : legal z) :
    evaluator.observe (VM.code z back) (clock z back) = some true ↔ Related z back ok := by
  rw [(evaluate z back).1,Option.some.injEq,VM.semantic z back ok]

end ATL.Encoding.Listed.Relation.StackSweep
