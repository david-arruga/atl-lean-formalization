import ATL.Encoding.ArrivalTicketHalt

/-! Charge framing and reversal once per row, regardless of the number
of later proposal scans. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open Wire.Pull.Header Slices Tags
variable {k p : Nat}

theorem exact_cost (ps : List Word) (w : Nat) :
    cost w ps = 2*ActionBits.size ps + ps.length*(2*w+4) := by
  induction ps with
  | nil => simp [cost,ActionBits.size]
  | cons p ps ih =>
    simp only [cost,ActionBits.size,price] at ih
    simp only [cost,ActionBits.size,List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul ps.length,price]
    omega

theorem limit (u b : Nat) (ps : List Word) (h : b+ps.length ≤ u) :
    time u b ps ≤ 5*(cache u b ps).length+2 := by
  have t : (cache u b ps).length = _ := (Tape.metrics u b ps h).2.1
  rw [time,exact_cost,t,Nat.mul_add ps.length,Nat.mul_add ps.length,Nat.mul_left_comm _ 2,
    Nat.mul_one,Nat.mul_comm _ 4]
  omega

def elapsed (u : Nat) : Nat → List (Part k p) → Nat
  | _,[] => 0
  | b,r::rs => time u b (ActionBits.store r.menus) + elapsed u (b+entries r.menus) rs

theorem directory (u b : Nat) (rs : List (Part k p)) (h : b+volume rs ≤ u) :
    elapsed u b rs ≤ 5*(Tape.directory u (build b) rs).written + 2*rs.length := by
  induction rs generalizing b with
  | nil => simp [elapsed,Tape.directory]
  | cons r rs ih =>
    change b + (entries r.menus + volume rs) ≤ u at h
    have e := ih (b+entries r.menus) (by omega)
    have g := limit u b (ActionBits.store r.menus) (by rw [Tags.count]; omega)
    rw [elapsed,Tape.directory,List.length_cons]
    simp only [Tape.next]
    change time _ _ _ + _ ≤ 5*((cache u b (ActionBits.store r.menus)).length + _) + _
    omega

def budget (N : Nat) := 20*N^2+2*N

theorem aggregate (x : GameInput) :
    elapsed (capacity (view x)).val x.states.val (parts x) ≤ budget (encodeGame x).length := by
  have e := directory (capacity (view x)).val x.states.val (parts x) (Nat.le_refl _)
  have f : (parts x).length ≤ (encodeGame x).length := by
    simpa [parts] using (GameBounds.decoded (decodeGame_encode x)).states
  have g := (Tape.valid x).1
  unfold budget
  omega

end ATL.Encoding.Listed.Forward.Ticket
