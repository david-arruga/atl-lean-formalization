import ATL.Encoding.ArrivalCommonRadixCompilerSharp

namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open DirectCost
variable (x : GameInput)

/-- Non-transfer row steps. The first dispatch starts the table pass,
the second returns from it. The length of the row code is charged separately. -/
def overhead : List (Forward.State x) → Nat
  | [] => 0
  | s::l =>
    let p := x.atoms.val
    let k := x.players.val
    let b := Direct.base x s
    let n := x.game.copies.length
    let w := indexWidth n
    let d := indexWidth x.states.val
    let f := (x.rows s).menus
    Driver.packTime p k b w d l.length + PrefixRun.steps f b n p +
      Driver.unpackTime p k b w d l.length + Advance.steps f d + 2 + overhead l

theorem transfer (l : List (Forward.State x)) :
    Driver.elapsed x l = overhead x l + (Driver.stream x l).length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [Driver.elapsed,Driver.rowTime,Driver.commands,Source.stream,ih,overhead]
    simp only [Driver.stream,List.flatMap_cons,List.flatMap_append,List.length_append]
    omega

/-- All input-dependent clocks and word lengths, with every dispatch
outside them collected into a constant. Count the two additional command
traversals and one output reversal, including the saved reference stacks. -/
def ledger (g : Bare.Game) :=
  let y := Bare.attach g
  let n := y.game.copies.length
  Pilot.time y + Census.time y + Gauge.widthTime n + Preamble.time y +
    overhead y (Driver.states y) + 2*(Driver.output y).length +
    RadixRow.total (Source.allRows y) + (encode (compact g)).length +
    g.states.val + g.atoms.val + g.players.val + n + indexWidth n + indexWidth g.states.val + 20

theorem exactTime (g : Bare.Game) : steps g = ledger g := by
  have h := congrArg List.length (word g)
  rw [List.length_append,List.length_append] at h
  simp only [steps,setup,emit,generate,Driver.steps,transfer,Join.handoff,RadixRow.steps,
    Source.dictionary_eq,assemble,ledger,Driver.output,volume]
  simp only [Bare.attach] at h ⊢
  omega

theorem fixedTime (g : Bare.Game) (K P : Nat) (k : g.players.val ≤ K) (p : g.atoms.val ≤ P) :
    let m := g.states.val+(Bare.attach g).game.transitionCount
    2*steps g ≤ 3200*((K+P+1)*m)^2 * max K (indexWidth m) := by
  intro m
  have pos : 0 < m := Nat.add_pos_left g.states.property _
  have h : B (Bare.attach g) ≤ (K+P+1)*m := by
    have := Nat.le_mul_of_pos_right (K+P) pos
    change g.players.val+g.atoms.val+g.states.val+(Bare.attach g).game.transitionCount ≤ _
    rw [Nat.succ_mul]
    unfold m at *
    omega
  have a : A (Bare.attach g) ≤ max K (indexWidth m) := by
    rw [A,FiniteCGS.length_copies]
    exact Nat.max_le.mpr ⟨Nat.le_trans k (Nat.le_max_left ..),Nat.le_max_right ..⟩
  apply Nat.le_trans (refined g)
  rw [layout,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) a

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
