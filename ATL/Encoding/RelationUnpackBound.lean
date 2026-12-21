import ATL.Encoding.RelationUnpackFields
import ATL.Encoding.RelationConsumerSpec

namespace ATL.Encoding.Listed.Relation.VM.Unpack
open Forward Wire.Pull.Project Validation

theorem parts {k p q : Nat} (xs : List (GameRow k p q)) :
    (xs.flatMap GameRow.bits).length = (xs.flatMap Streams.label).length +
      (xs.flatMap Streams.menu).length + (xs.flatMap Streams.dest).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,ih]
    simp only [GameRow.bits,Streams.label,Streams.menu,Streams.dest,MenuControl.input,
      List.length_append]
    omega

def budget (N : Nat) := Streams.budget N + 2*N + 6

theorem bound (x : Bare.Game) (N : Nat) (h : (Bare.bits x).length ≤ N) : time x ≤ budget N := by
  have g := Streams.split x
  rw [parts] at g
  have f := Streams.bound x
  have t := Nat.pow_le_pow_left h 2
  simp only [time,startTime,duration,List.length_reverse,point,putIndex_length,List.length_nil,
    Streams.labels,Streams.menus,Streams.destinations,budget,Streams.budget] at *
  omega

theorem growth (s : Model.State) (n : Nat) :
    (Model.run n s).2.result.length ≤ s.2.result.length+n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have g := ih (Model.step s)
    have h : (Model.step s).2.result.length ≤ s.2.result.length+1 := by
      change (Stack.update (Model.control s.1 (RowMachine.read s.2)).2.result s.2.result).length ≤ _
      cases (Model.control s.1 (RowMachine.read s.2)).2.result <;> simp [Stack.update] <;> omega
    rw [Model.run]
    omega

theorem emitted (z : Source) (ok : z.Valid) :
    (Bare.bits (Consumer.image z)).length ≤ Model.time z := by
  have g := growth (Model.boot (Model.source z ++ [])) (Model.time z)
  rw [(Model.first z ok []).1] at g
  change (push (Model.result z) []).length ≤ 0+Model.time z at g
  simp only [push,List.append_nil,List.length_reverse,Nat.zero_add] at g
  exact g

theorem onTape (z : Source) (ok : z.Valid) (N : Nat) (h : 2*Model.time z ≤ N) :
    let a := init (translated z)
    let x := Consumer.image z
    let n := 2*time x
    n ≤ 2*budget N ∧
    Local.after prog n a = Local.install (ready x .done) ∧
    ∀ j, Local.stopped prog (Local.after prog j a).phase = true ↔ n ≤ j :=
  ⟨Nat.mul_le_mul_left 2 (bound _ _ (Nat.le_trans (emitted z ok) (by omega))),physical _⟩

end ATL.Encoding.Listed.Relation.VM.Unpack
