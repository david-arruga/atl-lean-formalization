import ATL.Complexity.ATSOracleRoundsRun
import ATL.Complexity.ATSReplaySetupSingle
import ATL.Complexity.ATSStackOracleDecision

/-! Compile sequential verification to one physical oracle table.
Only the number-of-rounds exponent enters its finite construction.
The oracle checks witnesses, while this controller writes both masks,
submits the packets in order and returns the final bit. -/
namespace ATL.Complexity.ATSOracleRounds
open Encoding ATSStack

def wire : Track → Option ATSOracleTape.Raw.Track
  | .word => some .word
  | .left => some .right
  | _ => none

def program (s : Nat) :=
  Oracle.join (ATSOracleTape.Setup.one s) controller wire

theorem entry (s : Nat) (w : Word) (x : ATSOracleTape.Raw.Frame (s-1))
    (h : ATSOracleTape.Setup.Ready s w x) :
    Oracle.readyFor controller wire x.stacks = beginAt w [] ((w.length+2)^s) := by
  simp only [Oracle.readyFor,beginAt,controller,memory]
  congr 1
  funext k
  cases k with
  | word => exact h.2.1
  | left => exact h.2.2
  | _ => rfl

def bound (s n : Nat) :=
  let p := (n+2)^s
  12*p+1+p*cost n p

def degree (s : Nat) := s+(s+1)+5

theorem bound_power (s n : Nat) : bound s n ≤ (n+2)^(degree s) := by
  have b : n+2 ≤ (n+2)^(s+1) := by
    simpa using Nat.pow_le_pow_right (n := n+2) (by omega)
      (show 1 ≤ s+1 by omega)
  have c : (n+2)^s ≤ (n+2)^(s+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have d : 32 ≤ (n+2)^5 :=
    Nat.le_trans (by decide : 32 ≤ 2^5) (Nat.pow_le_pow_left (by omega) _)
  have pos : 0 < (n+2)^s := Nat.pow_pos (by omega)
  have u : 12*(n+2)^s + 1 ≤ (n+2)^s * 13 := by omega
  unfold degree bound
  dsimp only
  rw [Nat.pow_add (n+2) _ 5,Nat.pow_add,Nat.mul_assoc]
  refine Nat.le_trans (Nat.add_le_add_right u _) ?_
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have g := Nat.mul_le_mul_left ((n+2)^(s+1)) d
  unfold cost
  omega

variable {O : Word → Bool} {V L : Language} {s k : Nat}

theorem stack (oracle : Exact O V s k)
    (reduction : ∀ w, L w ↔ ATSSequential.projection V s k w) :
    Oracle.DecidesWithin (program s) O L (fun n => (n+2)^(degree s)) := by
  intro w
  obtain ⟨i,hi,ok⟩ := ATSOracleTape.Setup.single s w
  obtain ⟨b,y,tail,eq⟩ := decides_rounds oracle w
  rw [← entry s w _ ok] at tail
  obtain ⟨t,ht,final⟩ := Oracle.join_path (ATSOracleTape.Setup.one s) controller wire O
    w i ok.1 tail
  rw [Oracle.runFrom_initial] at final
  refine ⟨t,Nat.le_trans (Nat.le_trans ht ?_) (bound_power s w.length),
    b,?_,eq.trans (reduction w).symm⟩
  · unfold bound
    dsimp only
    omega
  · rw [Oracle.observe,program,final]; rfl

def exponent (s : Nat) := 6+(degree s+(degree s+1))

theorem controller_decides (oracle : Exact O V s k)
    (reduction : ∀ w, L w ↔ ATSSequential.projection V s k w) :
    ATSOracleTape.DecidesWithin (Oracle.compile (program s)) O L (exponent s) :=
  Oracle.polynomial _ _ _ (stack oracle reduction)

theorem physical (oracle : Exact O V s k)
    (reduction : ∀ w, L w ↔ ATSSequential.projection V s k w) :
    ∃ n a d, ∃ T : ATSOracleTape.Table n a, ATSOracleTape.DecidesWithin T O L d :=
  ⟨_,_,_,_,controller_decides oracle reduction⟩

end ATL.Complexity.ATSOracleRounds
