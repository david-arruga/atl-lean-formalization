import ATL.Encoding.ArrivalMeasureRows

/-! Both row traversals can charge a factor linear in the player count
to the same row segment. No factor multiplies the query length. -/
namespace ATL.Encoding.Listed.Forward.Measure
open Slices

theorem scans (x : GameInput) :
    let d := indexWidth x.states.val
    let u := Prime.total x
    let K := 11*x.players.val+8
    Census.elapsed d (parts x) ≤ K * mass x + 7*x.states.val ∧
    Feed.elapsed d u x.states.val (parts x) ≤
      RowMachine.elapsed u x.states.val (parts x) + K * mass x + 9*x.states.val := by
  intro d u K
  have g (ss : List (State x)) (b : Nat) :
      let rs := ss.map fun s => strip (x.rows s)
      let n := (ss.map fun s => (x.rows s).size).sum
      Census.elapsed d rs ≤ K*n + 7*ss.length ∧
      Feed.elapsed d u b rs ≤ RowMachine.elapsed u b rs + K*n + 9*ss.length := by
    induction ss generalizing b with
    | nil => simp [Census.elapsed,Feed.elapsed,RowMachine.elapsed]
    | cons s ss ih =>
      have a := Census.row_le (x.rows s)
      have f := Feed.bound u b (x.rows s)
      have e := ih (b+entries (strip (x.rows s)).menus)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Census.elapsed,Feed.elapsed,
        RowMachine.elapsed,Nat.mul_add,K,d,Nat.add_mul] at a f e ⊢
      omega
  have h := g (List.finRange x.states.val) x.states.val
  rw [List.length_finRange] at h
  exact h

theorem factor (x : GameInput) :
    (11*x.players.val+8)*mass x ≤ 44*(units x)^3 := by
  have a := (scale x).1
  have h := Nat.mul_le_mul (show 11*x.players.val+8 ≤ 11*units x by omega) (bound x)
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm (units x),← Nat.pow_succ] at h
  exact h

theorem census (x : GameInput) : Census.time x ≤ 44*(units x)^3+4*(units x)^2+8*units x+3 := by
  have a := (scans x).1
  have b := factor x
  have c := bound x
  have d := (scale x).2.1
  rw [Census.time,Census.price,raw,show (parts x).length = x.states.val by simp [parts]]
  omega

end ATL.Encoding.Listed.Forward.Measure
