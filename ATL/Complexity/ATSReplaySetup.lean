import ATL.Complexity.ATSReplaySetupSingle
import ATL.Complexity.ATSReplaySetupPair

/-! Common physical setup for the sequential and bounded writers.
Three independent unary power routines run on disjoint tracks of
one stack machine. The setup exports just four named tracks. -/
namespace ATL.Complexity.ATSOracleTape.Setup
open Encoding ATSStack

inductive Axis where
  | word | rounds | witness | horizon
  deriving DecidableEq

instance : Listing Axis where
  data := [.word,.rounds,.witness,.horizon]
  mem i := by cases i <;> simp

def values (w : Word) (p z H : Nat) : Stacks Axis Bool
  | .word => w
  | .rounds => List.replicate p true
  | .witness => List.replicate z true
  | .horizon => List.replicate H true

abbrev Tracks := Raw.Track ⊕ Raw.Track ⊕ Raw.Track

def port : Axis → Tracks
  | .word => .inl .word
  | .rounds => .inl .right
  | .witness => .inr (.inl .right)
  | .horizon => .inr (.inr .right)

abbrev Controls (s k j : Nat) :=
  Raw.Control (s-1) × Raw.Control (k-1) × Raw.Control (j-1)

def program (s k j : Nat) : Program (Controls s k j) Tracks Bool :=
  (one s).together ((one k).together (one j))

def degree (s k j : Nat) := max s (max k j) + 4

theorem enough (s k j e N : Nat) (le : e ≤ max s (max k j)) :
    12*(N+2)^e ≤ (N+2)^(degree s k j) := by
  have a := Nat.pow_le_pow_right (show N+2 > 0 by omega) le
  have b := Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 4
  rw [degree,Nat.pow_add,Nat.mul_comm 12]
  exact Nat.mul_le_mul a (Nat.le_trans (by decide : 12 ≤ 2^4) b)

theorem ready (e : Nat) (w : Word) (t : Nat) (le : 12*(w.length+2)^e ≤ t) :
    Ready e w ((one e).run w t) := by
  obtain ⟨i,h,r⟩ := single e w
  rw [(one e).past_stop r.1 (Nat.le_trans h le)]
  exact r

theorem prepared (s k j : Nat) (w : Word) :
    let r := (program s k j).run w ((w.length+2)^(degree s k j))
    (program s k j).answer r.control = some true ∧
    ∀ a, r.stacks (port a) =
      values w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j) a := by
  have p := ready s w _ (enough s k j s _ (by omega))
  have z := ready k w _ (enough s k j k _ (by omega))
  have H := ready j w _ (enough s k j j _ (by omega))
  simp only [program,Program.together_run]
  constructor
  · simp only [Program.together,Program.paired,p.1,z.1,H.1]
    rfl
  · intro a
    cases a with
    | word => exact p.2.1
    | rounds => exact p.2.2
    | witness => exact z.2.2
    | horizon => exact H.2.2

end ATL.Complexity.ATSOracleTape.Setup
