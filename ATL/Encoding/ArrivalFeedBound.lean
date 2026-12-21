import ATL.Encoding.ArrivalFeedCost

/-! The full walkthrough of the original row segment adds at most
a quadratic term to the sum of the stand-alone row times. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices

def budget (N : Nat) := 132*N^3 + 50*N^2 + 32*N + 1

def time (x : GameInput) :=
  elapsed (indexWidth x.states.val) (capacity (view x)).val x.states.val (parts x) + 1

theorem aggregate (x : GameInput) : time x ≤ budget (encodeGame x).length := by
  let d := indexWidth x.states.val
  let u := (capacity (view x)).val
  let K := 11*x.players.val+6
  have g (ss : List (Forward.State x)) (b : Nat) :
      let rs := ss.map fun s => strip (x.rows s)
      elapsed d u b rs ≤ RowMachine.elapsed u b rs +
        K * (ss.map fun s => (x.rows s).size).sum + 9*ss.length := by
    induction ss generalizing b with
    | nil => simp [elapsed,RowMachine.elapsed]
    | cons s ss ih =>
      have f := bound u b (x.rows s)
      have e := ih (b+entries (strip (x.rows s)).menus)
      simp only [List.map_cons,List.sum_cons,List.length_cons,elapsed,RowMachine.elapsed,
        Nat.mul_add,K,d] at e ⊢
      omega
  have h := g (List.finRange x.states.val) x.states.val
  simp only [List.length_finRange] at h
  let N := (encodeGame x).length
  have e : ((List.finRange x.states.val).map fun s => (x.rows s).size).sum ≤ N := by
    unfold N
    rw [encodeGame_length]
    omega
  have f : x.players.val ≤ N := by unfold N; rw [encodeGame_length]; omega
  have a : x.states.val ≤ N := by unfold N; rw [encodeGame_length]; omega
  have z := Nat.mul_le_mul (show K ≤ 11*N+6 by unfold K; omega) e
  rw [Nat.add_mul (11*N), Nat.mul_assoc 11 N,← Nat.pow_two] at z
  have r := RowMachine.valid x
  unfold RowMachine.budget at r
  change elapsed d u x.states.val (parts x) + 1 ≤ budget N
  change RowMachine.elapsed u x.states.val (parts x) ≤ 132*N^3+39*N^2+17*N at r
  change elapsed d u x.states.val (parts x) ≤ RowMachine.elapsed u x.states.val (parts x) + _ + _ at h
  unfold budget
  omega

end ATL.Encoding.Listed.Forward.Feed
