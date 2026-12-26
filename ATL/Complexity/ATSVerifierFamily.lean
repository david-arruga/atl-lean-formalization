import ATL.Complexity.ATSRecountGame
import ATL.Complexity.Decision

/-! A uniform indexed translation for a fixed deterministic verifier.
Both dimensions are computed from the word before invoking the writer.
The pricing convention is that of ATSVerifierWrite, with one counter
multiplication per power step. This is a bound for the indexed algorithm. -/
namespace ATL.Complexity.ATSVerifier.Family
open Encoding Guarded ATSClauses ATSOnWords
variable {n a : Nat} (M : Machine n a)

def measure : Word → Bill Nat
  | [] => ⟨0,2⟩
  | _ :: w =>
    let t := measure w
    ⟨t.out+1,t.cost+4⟩

def power (b : Nat) : Nat → Bill Nat
  | 0 => ⟨1,2⟩
  | k+1 =>
    let t := power b k
    ⟨t.out*b,t.cost+4⟩

theorem measure_eq (w : Word) : measure w = ⟨w.length,4*w.length+2⟩ := by
  induction w with
  | nil => rfl
  | cons _ w ih => simp [measure,ih]; omega

theorem power_eq (b k : Nat) : power b k = ⟨b^k,4*k+2⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [power,ih,Nat.pow_succ]; omega

/-- The witness length is the first component and the horizon the second.
The exponent parameters belong to the fixed verifier family. -/
def prepare (k j : Nat) (w : Word) : Bill (Nat × Nat) :=
  let d := measure w
  let b := d.out + 2
  let p := power b k
  let h := power b j
  ⟨(p.out,h.out),d.cost+p.cost+h.cost+10⟩

theorem prepare_eq (k j : Nat) (w : Word) :
    prepare k j w = ⟨((w.length+2)^k,(w.length+2)^j),4*w.length+4*(k+j)+16⟩ := by
  simp [prepare,measure_eq,power_eq]
  omega

def write (k j : Nat) (w : Word) : Emit.Tape :=
  let t := prepare k j w
  Emit.extra t.cost (ATSRecount.toGame M t.out.2 t.out.1 w)

def language (k j : Nat) : Language :=
  fun w => HasWitness M ((w.length+2)^j) ((w.length+2)^k) w

def Fits (k j N : Nat) := 2*N+1+(N+2)^k ≤ (N+2)^j

def coefficient (n a k j : Nat) :=
  (4*(k+j)+20) + gameFactor n a * 64

theorem base_le (k j N : Nat) (fit : Fits k j N) : N+2 ≤ (N+2)^j := by
  have p := Nat.one_le_pow k (N+2) (by omega)
  unfold Fits at fit
  omega

theorem setup_bound (k j N d : Nat) (fit : Fits k j N) (hd : 0 < d) :
    4*N+4*(k+j)+16 ≤ (4*(k+j)+20)*(N+2)^(j*d) := by
  rw [Nat.pow_mul,Nat.add_mul]
  have h := Nat.le_trans (base_le k j N fit)
    (Nat.le_self_pow (Nat.ne_of_gt hd) _)
  have := Nat.le_mul_of_pos_right (4*(k+j)) (show 0 < ((N+2)^j)^d by omega)
  omega

theorem scale (H c d : Nat) (p : 0 < H) :
    c * (H+1)^d ≤ c * 2^d * H^d := by
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem write_eq (k j : Nat) (w : Word) :
    write M k j w = Emit.extra (4*w.length+4*(k+j)+16)
      (ATSRecount.toGame M ((w.length+2)^j) ((w.length+2)^k) w) := by
  simp only [write,prepare_eq]

/-- Expose the extra payment for recomputing the two CNF dimensions
even when the shape pass in the writer would suffice. -/
theorem write_cost (k j : Nat) (w : Word) :
    let H := (w.length+2)^j
    let p := (w.length+2)^k
    (write M k j w).cost = (4*w.length+4*(k+j)+16) +
      ((ATSVerifier.toGame M H p w).cost + ATSRecount.dimensionsFee (formula M H p w)) := by
  rw [write_eq]
  exact congrArg (fun z => 4*w.length+4*(k+j)+16 + z) (ATSRecount.game_extra M _ _ w)

theorem write_bound (k j : Nat) (w : Word) (fit : Fits k j w.length) :
    (write M k j w).cost ≤ coefficient n a k j * (w.length+2)^(j*6) := by
  rw [write_eq,coefficient,Nat.add_mul]
  refine Nat.add_le_add (setup_bound _ _ _ _ fit (by decide)) ?_
  rw [Nat.pow_mul]
  exact Nat.le_trans (ATSRecount.game_six M _ _ w fit)
    (scale _ _ 6 (Nat.pow_pos (by omega)))

/-- A single algorithm on all binary inputs. Every output satisfies the
pointed, valid, one-step promise, independently of witness existence. -/
theorem transfer (k j : Nat) (w : Word) (fit : Fits k j w.length) :
    let t := write M k j w
    Promised t.out ∧ (Pre t.out ↔ language M k j w) ∧
    (Holds t.out ↔ language M k j w) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ coefficient n a k j * (w.length+2)^(j*6) := by
  refine ⟨?_,?_,?_,(write M k j w).paid,write_bound M k j w fit⟩
  all_goals
    rw [write_eq]
    obtain ⟨p,h,e,_⟩ := ATSRecount.transfer M _ _ w fit
    first | exact p | exact h | exact e

end ATL.Complexity.ATSVerifier.Family
