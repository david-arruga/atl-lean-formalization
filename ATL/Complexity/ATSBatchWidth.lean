import ATL.Complexity.ATSBatchInvoice

/-! Compare the bit widths for source states and query variables.
For any positive row count q the ratio floor(N/q) fits in a power
of two with that many bits. The extra charge for all q rows is at
most N. The source accounts for q state identifiers as soon as
there are at least q memberships in total. -/
namespace ATL.Complexity.ATSBatch
open Encoding ATSOracle

theorem width_product (q N : Nat) (hq : 0 < q) :
    q*indexWidth (2*N+1) ≤ q + q*indexWidth q + N := by
  have b : N < 2^(indexWidth q) * 2^(N/q) :=
    Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ N hq)
      (Nat.mul_le_mul (indexWidth_fits q) (Nat.lt_two_pow_self (n:=N/q)))
  have w : indexWidth (2*N+1) ≤ 1 + (indexWidth q + N/q) := by
    refine (indexWidth_le_iff ..).mpr ⟨Nat.add_pos_left (by decide) _,?_⟩
    rw [Nat.pow_add,Nat.pow_one,Nat.pow_add]
    omega
  have a := Nat.mul_le_mul_left q w
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at a
  have := Nat.mul_div_le N q
  omega

variable (x : Source)

theorem entries :
    x.states.val*x.players.val ≤ x.menuEntries := by
  have per (s : Location x) :
      x.players.val ≤ Listed.choices (x.rows s).menus := by
    have e := GameBounds.sum_mono (List.finRange x.players.val) (fun _ => 1)
      (fun a => ((x.rows s).menus a).val) (fun a => ((x.rows s).menus a).property)
    simpa only [List.map_const',List.sum_replicate_nat,List.length_finRange,
      Nat.mul_one,Listed.choices] using e
  have h := GameBounds.sum_mono (List.finRange x.states.val) (fun _ => x.players.val)
    (fun s => Listed.choices (x.rows s).menus) per
  simpa only [List.map_const',List.sum_replicate_nat,List.length_finRange,
    Listed.Source.menuEntries,Listed.Source.total] using h

/-- This condition is weaker than validity. Empty proposals and
empty rows are allowed provided there are enough memberships
elsewhere to cover one identifier per row. -/
def Funded := x.states.val ≤ x.memberships

theorem funded (ok : x.Valid) : Funded x :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ x.players.property)
    (Nat.le_trans (entries x) (x.menu_bound ok))

theorem wire :
    2*x.states.val + x.states.val*x.players.val + 2*x.menuEntries +
      x.memberships*(1+indexWidth x.states.val) ≤ size x := by
  have := Nat.le_mul_of_pos_right x.states.val x.atoms.property
  rw [size,Listed.Wire.length,Nat.mul_add x.states.val]
  unfold Listed.Source.framing
  omega

theorem rate_bound (h : Funded x) : x.states.val * rate x ≤ 96*size x := by
  unfold Funded at h
  have a := width_product x.states.val (size x) x.states.property
  have b := Nat.mul_le_mul_right (indexWidth x.states.val) h
  have c := wire x
  have d := Nat.le_mul_of_pos_right x.states.val x.players.property
  rw [Nat.mul_add x.memberships,Nat.mul_one] at c
  rw [rate,Nat.mul_add,Nat.mul_left_comm x.states.val 48]
  omega

end ATL.Complexity.ATSBatch
