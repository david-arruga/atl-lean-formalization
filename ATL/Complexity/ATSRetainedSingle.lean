import ATL.Complexity.ATSRetainedMeasure

/-! The two unconditioned suffix transformations consume only a
single stream. Player, state and mask counts are reconstructed by
physical commands, including for a one-state target. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {n a : Nat} (M : Machine n a)

theorem seqMeter (s k d : Nat) (w : Word) :
    let x := levels M s k d w
    let j := ATSSequential.exponent s k d
    ∃ z, (meter true).Path ((meter true).enter inlet (fun _ => seqRows x))
        ((w.length+2)^(degree n a j*5+10+6)) z ∧
      (meter true).answer z.control = some true ∧
      Program.route outlet [] z.stacks = shape true x.m x.n x.p := by
  let x := levels M s k d w
  have p : 0 < (ATSSNSAT.states x.n x.p).length := by
    rw [ATSSNSAT.states_length]
    exact Nat.mul_pos (by omega) x.positive
  obtain ⟨z,l,ok,r⟩ := meterPath true (ATSSNSAT.directory x.game).row p
  dsimp only [seqRows]
  rw [← Flat.streaming]
  refine ⟨z,l.mono (meterCost (Nat.le_trans (Nat.le_add_left ..)
    (sequential_table M s k d w))),ok,?_⟩
  rw [ATSSNSAT.states_length,ATSSNSAT.players_length] at r
  exact r

theorem oneMeter (k d : Nat) (w : Word) :
    let f := clauses M k d w
    let j := ATSVerifier.Family.exponent k d
    ∃ z, (meter false).Path ((meter false).enter inlet (fun _ => oneRows f))
        ((w.length+2)^(degree n a j*5+10+6)) z ∧
      (meter false).answer z.control = some true ∧
      Program.route outlet [] z.stacks =
        shape false (ATSClauses.CNF.variables f) (ATSClauses.CNF.count f) 1 := by
  let f := clauses M k d w
  have p : 0 < (ATSClauses.states (ATSClauses.CNF.count f)).length := by
    rw [ATSClauses.states_length]
    omega
  obtain ⟨z,l,ok,r⟩ := meterPath false (ATSClauses.row (ATSClauses.CNF.translate f)) p
  dsimp only [oneRows]
  rw [← Flat.streaming]
  refine ⟨z,l.mono (meterCost (Nat.le_trans (Nat.le_add_left ..)
    (bounded_table M k d w))),ok,?_⟩
  rw [ATSClauses.states_length,ATSClauses.players_length] at r
  exact r

theorem seqSingle (s k d : Nat)
    (g : Generates s k (ATSSequential.exponent s k d)
      (single fun w => seqRows (levels M s k d w))) :
    Setup.Suffix s k (ATSSequential.exponent s k d) (Setup.sequential M) := by
  apply seqSuffix M s k d
  apply measuredSeq (m:=fun w => (levels M s k d w).m) (n:=fun w => (levels M s k d w).n)
    (e:=degree n a (ATSSequential.exponent s k d)) g _ (sequential M s k d)
  exact g.bind (e:=degree n a (ATSSequential.exponent s k d)*5+10+6)
    (meter true) inlet outlet (seqMeter M s k d)

theorem oneSingle (k d : Nat)
    (g : Generates 0 k (ATSVerifier.Family.exponent k d)
      (single fun w => oneRows (clauses M k d w))) :
    Setup.Suffix 0 k (ATSVerifier.Family.exponent k d) (Setup.bounded M) := by
  apply oneSuffix M k d
  apply measuredOne (m:=fun w => ATSClauses.CNF.variables (clauses M k d w))
    (n:=fun w => ATSClauses.CNF.count (clauses M k d w)) g
  exact g.bind (e:=degree n a (ATSVerifier.Family.exponent k d)*5+10+6)
    (meter false) inlet outlet (oneMeter M k d)

end ATL.Complexity.ATSRetained
