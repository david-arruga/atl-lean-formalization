import ATL.Complexity.ATSSequentialSize
import ATL.Complexity.ATSSNSATLinkWriter

/-! Indexed writer for the complete verifier-to-model reduction.
The two constant-time slot offsets are the arithmetic expressions
in History.address, with extra setup for a two-row directory. The
prepared arrays give the writer random access to a shared block of
triples and the per-level control triples. -/
namespace ATL.Complexity.ATSSequential
open Encoding ATSVerifier ATSClauses ATSSNSAT
variable {n a : Nat} (M : Machine n a) (H p k : Nat) (w : Word) (pos : 0 < p)

def build : ATSClauses.Emit.Tape :=
  let v := generate M H (p+p+k) w
  let g := Link.prepare v.out (History.slot n a H p k)
  ATSClauses.Emit.extra (v.cost + g.cost + 32*(p+1)) (ATSSNSAT.write g.out pos)

theorem build_eq :
    (build M H p k w pos).out = reduction (game M H p k w) pos := by
  dsimp only [build,ATSClauses.Emit.extra]
  rw [Link.prepare_out,generate_out]
  exact (compiled _ _).1

def factor16 (n a : Nat) := 2001033*(factor n a+4)^8

theorem build_cost (fit : 2*w.length+1+(p+p+k) ≤ H) :
    (build M H p k w pos).cost ≤ factor16 n a * (H+1)^16 := by
  let B := cap n a H
  obtain ⟨u,v,t,y⟩ := limits M H p k w fit
  have c := Link.prepare_bound (formula M H (p+p+k) w) (History.slot n a H p k)
    B (by omega) t
  have b := Power.eighth (game M H p k w) pos B u v t
  have g : (B+1)^2 ≤ (B+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have f : B+1 ≤ (B+1)^8 := Nat.le_self_pow (by decide) _
  dsimp only [build,ATSClauses.Emit.extra]
  rw [Link.prepare_out,generate_out]
  have z : ((B+1)^8) ≤ (factor n a+4)^8*(H+1)^16 :=
    Power.scale (factor n a+3) H 2 8
  unfold factor16
  rw [Nat.mul_assoc 2001033]
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2001033 z)
  unfold game at b
  omega

end ATL.Complexity.ATSSequential
