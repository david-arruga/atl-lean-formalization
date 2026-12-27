import ATL.Complexity.ATSPrintDimensions

/-! Instantiate the common dimension bound on the actual games.
The only fit assumptions needed by the two dimension lemmas follow
from the chosen verifier horizons. No assumption on acceptance or
validity of the source word is needed. -/
namespace ATL.Complexity.ATSPrintDimensions
open Encoding ATSVerifier.Family ATSClauses ATSOracleTape
variable {n a : Nat} (M : Machine n a)

def levels (s k d : Nat) (w : Word) : ATSSNSAT.Input.Data :=
  ATSSequential.data M ((w.length+2)^ATSSequential.exponent s k d)
    ((w.length+2)^s) ((w.length+2)^k) w (Nat.pow_pos (by omega))

def clauses (k d : Nat) (w : Word) :=
  (Bounded.generateAll M ((w.length+2)^exponent k d) ((w.length+2)^k) w).out

theorem sequential_bytes (s k d : Nat) (w : Word) :
    let x := levels M s k d w
    Setup.bytes s k (ATSSequential.exponent s k d) (Setup.sequential M) w =
      ATSSNSAT.reduction x.game x.positive := by
  dsimp only [Setup.bytes,Setup.sequential]
  rw [dif_pos (Nat.pow_pos (by omega)),ATSSequential.build_eq]
  rfl

theorem bounded_bytes (k d : Nat) (w : Word) :
    Setup.bytes 0 k (exponent k d) (Setup.bounded M) w =
      Listed.Wire.encode (numbered (CNF.translate (clauses M k d w))) := by
  dsimp only [Setup.bytes,Setup.bounded,Bounded.gameWord,ATSRecount.fromCNF,
    CNF.toGame,Emit.extra,clauses]
  rw [CNF.writer_out,Emit.write_eq]

theorem sequential (s k d : Nat) (w : Word) :
    let j := ATSSequential.exponent s k d
    let x := levels M s k d w
    Fits ((w.length+2)^degree n a j) x.m x.n x.p ((8*x.n+3)*x.p) := by
  let j := ATSSequential.exponent s k d
  let H := (w.length+2)^j
  let B := ATSSequential.cap n a H
  let x := levels M s k d w
  have t : x.m ≤ B ∧ x.n ≤ B ∧ x.p ≤ B := by
    obtain ⟨m,c,p,_⟩ := ATSSequential.limits M H _ _ w (ATSSequential.horizon s k d w.length).1
    exact ⟨m,c,p⟩
  have u := ATSSNSAT.Power.states_bound x.n x.p B t.2.1 t.2.2
  have z : B+1 ≤ (B+1)^2 := Nat.le_self_pow (by decide) _
  apply of_total
  apply Nat.le_trans _ (Nat.le_trans (step_bound n a H) (common n a j w.length))
  change x.m+x.n+x.p+(8*x.n+3)*x.p+1 ≤ 12*(B+1)^2
  omega

theorem bounded (k d : Nat) (w : Word) :
    let j := exponent k d
    let f := clauses M k d w
    Fits ((w.length+2)^degree n a j) (CNF.variables f) (CNF.count f) 1 (8*CNF.count f+1) := by
  let j := exponent k d
  let H := (w.length+2)^j
  let f := clauses M k d w
  let B := Bounded.multiplier n a*(H+1)^3
  have t : CNF.variables f ≤ B ∧ CNF.count f ≤ B := by
    obtain ⟨m,c,_⟩ := Bounded.summary M H ((w.length+2)^k) w (admissible k d w.length)
    exact ⟨m,c⟩
  apply of_total
  apply Nat.le_trans _ (Nat.le_trans (one_bound n a H) (common n a j w.length))
  change CNF.variables f+CNF.count f+1+(8*CNF.count f+1)+1 ≤ 10*B+3
  omega

end ATL.Complexity.ATSPrintDimensions
