import ATL.Encoding.ArrivalCommonStrideHalt

/-! Specialize the physical register loop to the exact list field of
a selected action. These parameters describe initial tape contents.
They are not a free computation performed by the finite controller. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stride
open Blocks

theorem fields {u : Nat} (xs : List (Fin u)) :
    putHeader xs.length (payload (indexWidth u) (xs.map Fin.val)) =
      (Field.dest u).list.bits xs := by
  have e : payload (indexWidth u) (xs.map Fin.val) = xs.flatMap (Field.dest u).bits := by
    unfold payload
    rw [List.flatMap_map]
    exact congrArg (fun f => xs.flatMap f) (funext fun i => wire i)
  rw [e]
  exact putHeader_append xs.length [] _

structure Plan where
  blocks : Nat
  span : Nat
  bits : Nat
  origin : Nat
  gap : Nat
  deriving Repr, DecidableEq

namespace Plan
variable (p : Plan)
def input := start p.blocks p.span p.bits p.origin p.gap
def ticks := 2*time p.blocks p.span p.bits
def word := putHeader (p.blocks*p.span) (output p.blocks p.span p.bits p.origin p.gap)
def result := finish p.span p.bits (p.origin+p.blocks*(p.span+p.gap)) p.gap

end Plan

theorem plan_halt (p : Plan) (v : Word) (h : p.word = v) :
    Local.after prog p.ticks (Local.install p.input) = Local.install (p.result v) ∧
    ∀ t, Local.stopped prog (Local.after prog t (Local.install p.input)).phase = true ↔
      p.ticks ≤ t := by
  subst v
  exact physical ..

variable (x : GameInput) (s : State x) (a : Player x) (i : Act x s a)

def plan : Plan :=
  let d := (x.rows s).menus
  let w := after d a
  ⟨before d a,w,indexWidth x.game.copies.length,Direct.base x s + i.val*w,((d a).val-1)*w⟩

theorem stride (d r : Nat) (h : 0 < d) : r + (d-1)*r = d*r := by
  rw [Nat.add_comm,← Nat.succ_mul,show (d-1).succ = d by omega]

theorem plan_eq : (plan x s a i).word =
    (Field.dest x.game.copies.length).list.bits (cell x s a i) := by
  let d := (x.rows s).menus
  have len : (cell x s a i).length = before d a * after d a := by
    have e := congrArg List.length (values x s a i)
    rw [List.length_map] at e
    exact e.symm.trans (count d a i _)
  rw [← fields,len,← values]
  unfold Plan.word plan output
  dsimp only
  rw [stride _ _ (d a).property]
  rfl

theorem proposal_halt :
    let p := plan x s a i
    let v := (Field.dest x.game.copies.length).list.bits (Forward.proposal x s a i)
    Local.after prog p.ticks (Local.install p.input) = Local.install (p.result v) ∧
    ∀ t, Local.stopped prog (Local.after prog t (Local.install p.input)).phase = true ↔
      p.ticks ≤ t := by
  apply plan_halt
  rw [plan_eq,cell_eq]

end ATL.Encoding.Listed.Forward.Common.Restricted.Stride
