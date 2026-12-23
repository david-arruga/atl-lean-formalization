import checks.Noncompactness

/-! Exhaust all one-atom models with one binary-action player through three
states. Compare the finite checker with direct enumeration of action words.
The check uses every initial state, including states outside the start orbit. -/
namespace ATL.Checks.NoncompactnessTables
open ATL.Noncompactness ATL.Checks.Noncompactness

def game (k t mask : Nat) : FiniteCGS 1 (k+1) 1 where
  players_pos := by decide
  moveCount _ _ := 2
  moves_pos _ _ := by decide
  label s _ := mask.testBit s.val = true
  transition s j :=
    ⟨(t / (k+1)^(2*s.val + (j 0).val)) % (k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def trial (k t mask : Nat) (s : Fin (k+1)) : Bool := Id.run do
  let models := (game k t mask).check (fun v _ => inferInstanceAs (Decidable (mask.testBit v.val = true)))
  let mut forced := true
  let mut delays := Array.replicate (k+1) true
  for word in [:2^k] do
    let mut v := s.val
    let mut hit := false
    for i in [:k+1] do
      if mask.testBit v then
        hit := true
        delays := delays.set! i false
      let action := (word.testBit i).toNat
      v := t / (k+1)^(2*v+action) % (k+1)
    forced := forced && hit
  unless forced == models goal (noneIn,((),()),()) s do return false
  for i in [:k+1] do
    unless models (delay i) (ready i) s == delays[i]! do return false
  return !(forced && delays.all id)

def check (k : Nat) :=
  (List.range ((k+1)^(2*(k+1)))).all fun t =>
    (List.range (2^(k+1))).all fun mask =>
      (List.finRange (k+1)).all (trial k t mask)

/-- info: true -/
#guard_msgs in
#eval (List.range 3).all check

end ATL.Checks.NoncompactnessTables
