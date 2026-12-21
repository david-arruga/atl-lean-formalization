import ATL.Encoding.ArrivalMeasureSetup

/-! Reserve the actual suffix products of each menu. There are at most
k layers of stored words and one further layer of empty records. -/
namespace ATL.Encoding.Listed.Forward.Measure
open Slices

theorem layers (x : GameInput) :
    let B := units x
    Ticket.generation (parts x) ≤ 30*B^3+19*B^2+2*B := by
  intro B
  have g (ss : List (State x)) :
      let profileCount := (ss.map fun s => entries (x.rows s).menus).sum
      let rs := ss.map fun s => strip (x.rows s)
      Ticket.generation rs ≤ (ss.map fun s => (x.rows s).size).sum + 2*ss.length +
        15*(2*(x.players.val*(profileCount*B))+(x.players.val+1)*profileCount) := by
    induction ss with
    | nil => simp [Ticket.generation]
    | cons s ss ih =>
      let d := (x.rows s).menus
      have h := Generate.written d
      rw [Generate.words] at h
      have c : choices d ≤ B := localChoices x s
      have b := Nat.le_trans h (Nat.mul_le_mul_left _
        (Nat.le_trans (ActionBits.storage d) (Nat.mul_le_mul_left _ c)))
      have a := Layer.layers d
      have f := Cache.cells d
      have l := Layer.input_le (x.rows s)
      rw [Generate.records] at a
      simp only [Ticket.generation,List.map_cons,List.sum_cons,List.length_cons,
        Nat.add_mul _ _ B,Nat.mul_add x.players.val,Nat.mul_add (x.players.val+1)] at ih ⊢
      change Layer.time d + _ ≤ _
      rw [Layer.time]
      unfold d at *
      omega
  have f := g (List.finRange x.states.val)
  simp only [List.length_finRange,← GameBounds.count_eq] at f
  obtain ⟨k,q,m,_⟩ := scale x
  have a := Nat.mul_le_mul k m
  have b := Nat.mul_le_mul (Nat.le_of_succ_le k) (Nat.mul_le_mul_right B m)
  have h := bound x
  unfold mass at h
  change Ticket.generation (parts x) ≤ _ at f
  rw [Nat.pow_succ B 2,Nat.pow_two,Nat.mul_comm (B*B)]
  unfold B at *
  rw [Nat.pow_two] at h
  omega

end ATL.Encoding.Listed.Forward.Measure
