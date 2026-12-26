import ATL.Complexity.ATSSequentialGame
import ATL.Complexity.ATSSNSATPowerInput

/-! The two history blocks add three control clauses per level.
A single quadratic dimension bound covers the whole shared
tableau and controls. In particular no earlier answers are run
to produce the symbols of the sequential instance. -/
namespace ATL.Complexity.ATSSequential
open Encoding ATSVerifier ATSClauses ATSSNSAT
variable {n a : Nat} (M : Machine n a) (H p k : Nat) (w : Word)

def cap (n a H : Nat) := (factor n a + 3)*(H+1)^2

theorem limits (fit : 2*w.length+1+(p+p+k) ≤ H) :
    let f := formula M H (p+p+k) w
    CNF.variables f ≤ cap n a H ∧ CNF.count f+3*p ≤ cap n a H ∧
    p ≤ cap n a H ∧ (generate M H (p+p+k) w).cost ≤ cap n a H := by
  obtain ⟨_,_,_,v,c,t⟩ := all_bounds M H (p+p+k) w fit
  have b : H+1 ≤ (H+1)^2 := Nat.le_self_pow (by decide) _
  dsimp only [cap]
  rw [Nat.add_mul]
  exact ⟨by omega,by omega,by omega,by omega⟩

def data (pos : 0 < p) : ATSSNSAT.Input.Data :=
  ⟨_,_,p,game M H p k w,pos⟩

theorem source_length (pos : 0 < p) (fit : 2*w.length+1+(p+p+k) ≤ H) :
    (ATSSNSAT.Input.encode (data M H p k w pos)).length ≤
      12*(factor n a+4)^3*(H+1)^6 := by
  obtain ⟨u,v,t,_⟩ := limits M H p k w fit
  exact Power.encoded_scaled (data M H p k w pos) (factor n a+3) H 2 u v t

theorem generated_bound (pos : 0 < p) (fit : 2*w.length+1+(p+p+k) ≤ H) :
    (ATSSNSAT.write (game M H p k w) pos).cost ≤
      2000000*(factor n a+4)^8*(H+1)^16 := by
  obtain ⟨u,v,t,_⟩ := limits M H p k w fit
  exact Power.scaled _ pos (factor n a+3) H 2 u v t

end ATL.Complexity.ATSSequential
