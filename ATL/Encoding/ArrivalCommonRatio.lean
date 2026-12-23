import ATL.Encoding.ArrivalCommonSavings

/-! The intermediate table can cost a full factor of the number of
players compared to the shortest compact output. This factor belongs
to the two-stage schedule, even after improving its final readout. -/
namespace ATL.Encoding.Listed.Forward.Common.Savings
open Wire.Pull.Project.Expand

theorem upper (g : Bare.Game) :
    (Bare.encode (Bare.table g)).length ≤ (g.players.val+2)*(encode (compact g)).length := by
  let d := compact g
  let B := 1 + indexWidth d.states.val
  let L := (encode d).length
  have refs : localRefs d ≤ L := by
    have r := references g
    change localRefs d + _ = d.keys.val*d.players.val at r
    unfold L
    rw [length,Nat.mul_add d.keys.val (d.atoms.val+1)]
    omega
  have e := balance g
  rw [FiniteCGS.shared_exact] at e
  have floor : (Bare.attach g).game.transitionCount * B + localRefs d ≤ L := by
    have a := Nat.mul_le_mul_right B (profile_floor g)
    unfold L
    have r := references g
    change localRefs d + _ = d.keys.val*d.players.val at r
    rw [length,Nat.mul_add d.keys.val (d.atoms.val+1)]
    change _ ≤ memberships d*B at a
    unfold B d at *
    omega
  have pay := Nat.mul_le_mul_left g.players.val floor
  rw [Nat.mul_add,← Nat.mul_assoc] at pay
  have := Nat.le_mul_of_pos_left (localRefs d) g.players.property
  change _ ≤ (g.players.val+2)*L
  rw [Nat.add_mul]
  change _ + g.states.val + memberships d*B = L + 2*localRefs d +
    g.players.val*(Bare.attach g).game.transitionCount*B at e
  omega

theorem diagonal_size (n : Nat) :
    let g := Full.exampleGame (n+1)
    (encode (compact g)).length ≤ 20 * (n+2) * indexWidth (n+3) := by
  intro g
  let d := compact g
  have u : d.states.val = n+3 := by
    change (Forward.output (Diagonal.game (n+1))).states.val = _
    rw [Forward.states,Diagonal.count]
    change 1+(n+1+1) = _
    omega
  have k : d.players.val = n+2 := rfl
  have q : d.keys.val = 1 := rfl
  have p : d.atoms.val = 1 := rfl
  have m : memberships d = 2*(n+2) := (diagonal n).2.2.1
  have a : proposals d ≤ memberships d := proposal_budget g
  have b := indexWidth_pos (n+3)
  have c := Nat.le_mul_of_pos_right (n+2) b
  have f := Nat.le_mul_of_pos_left (indexWidth (n+3)) (show 0 < n+2 by omega)
  change (encode d).length ≤ _
  rw [length,u,k,q,p,m,show indexWidth 1 = 1 by rfl,Nat.mul_one,Nat.one_mul,
    Nat.mul_add (2*(n+2)),Nat.mul_one,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem diagonal_ratio (n : Nat) :
    let g := Full.exampleGame (n+1)
    g.players.val*(encode (compact g)).length ≤ 20*(Bare.encode (Bare.table g)).length := by
  intro g
  let d := Bare.table g
  have u : d.states.val = n+3 := by
    change (Forward.output (Diagonal.game (n+1))).states.val = _
    rw [Forward.states,Diagonal.count]
    change 1+(n+1+1) = _
    omega
  have b : (Bare.attach g).game.sharedCount = (n+2)^2 := (diagonal n).2.2.2.1
  have pay : (Bare.attach g).game.sharedCount * indexWidth d.states.val ≤ Writer.dictBits d :=
    Writer.payload_le (Bare.attach g)
  rw [b,u,Nat.pow_two,Nat.mul_assoc] at pay
  change (n+2)*(encode (compact g)).length ≤ 20*(Bare.encode d).length
  apply Nat.le_trans (Nat.mul_le_mul_left _ (diagonal_size n))
  rw [Writer.length,Nat.mul_assoc,Nat.mul_left_comm (n+2) 20]
  omega

end ATL.Encoding.Listed.Forward.Common.Savings
