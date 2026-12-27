import ATL.Complexity.ATSFlagHardness
import ATL.Complexity.ATSReplayDeadline

/-! A computation specified only on a family of inputs can be made
total by a physical clock. The theorem preserves the prescribed bit
on those inputs. It does not recognize membership in the family. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSStack ATSOracleTape.Setup
variable {Q K : Type} (P : Program Q K Bool) (link : K → Option Unit) (d : Nat)

def clockWire : Option K → Option Axis
  | none => some .horizon
  | some i => (link i).map (fun _ => .word)

def sample (w : Word) :=
  P.answer (P.runFrom (P.enter link (fun _ => w)) (17*(w.length+2)^d+16)).control

def language : Language := fun w => sample P link d w = some true

theorem clockEntry (w : Word) :
    entry P.limit id (clockWire link) w ((w.length+2)^0) ((w.length+2)^0) ((w.length+2)^d) =
      Program.wrap (P.enter link (fun _ => w)) (List.replicate ((w.length+2)^d) true) 16 := by
  simp only [entry,Program.enter,Program.wrap,List.map_id,Program.limit]
  congr 1
  funext k
  cases k with
  | none => rfl
  | some i =>
    simp only [Program.route,clockWire]
    rcases link i with _ | ⟨⟩ <;> rfl

theorem clockBound (N d : Nat) :
    17*(N+2)^d+16+1 ≤ (N+2)^(d+6) := by
  have a := Nat.one_le_pow d (N+2) (by omega)
  have b := Nat.mul_le_mul_left ((N+2)^d) (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 6)
  rw [Nat.pow_add]
  omega

theorem total : (feed P.limit id id (clockWire link) 0 0 d).DecidesWithin
    (language P link d) (fun N => (N+2)^(max (degree 0 0 d) (d+6)+2)) := by
  intro w
  let t := 17*(w.length+2)^d+16
  obtain ⟨y,h,c⟩ := P.deadline t (P.enter link (fun _ => w))
    (List.replicate ((w.length+2)^d) true) 16 (by rw [List.length_replicate]; rfl)
  rw [← clockEntry P link d w] at h
  obtain ⟨i,le,eq⟩ := feed_path P.limit id id (clockWire link) 0 0 d (fun _ => rfl) w _ _
    (h.mono (clockBound w.length d))
  rw [Program.runFrom_initial] at eq
  refine ⟨i,Nat.le_trans le (feed_bound ..),(sample P link d w).getD false,?_,?_⟩
  · rw [Program.observe,eq]
    change P.limit.answer y.control = _
    unfold Program.Captures at c
    change (match sample P link d w with
      | none => P.limit.answer y.control = some false
      | some b => P.limit.answer y.control = some b ∧ _) at c
    cases e : sample P link d w <;> rw [e] at c
    · exact c
    · exact c.1
  · unfold language
    cases sample P link d w <;> simp

theorem polynomial [Listing Q] [Listing K] : InP (language P link d) :=
  Program.inP _ _ (total P link d)

theorem agree (w : Word) (b : Bool) {y : State Q K Bool}
    (h : P.Path (P.enter link (fun _ => w)) ((w.length+2)^d) y)
    (e : P.answer y.control = some b) : language P link d w ↔ b = true := by
  unfold language sample
  rw [P.stable h e (by omega : (w.length+2)^d ≤ 17*(w.length+2)^d+16),e]
  simp

end ATL.Complexity.ATSPromise
