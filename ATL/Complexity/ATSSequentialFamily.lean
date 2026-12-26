import ATL.Complexity.ATSSequentialWrite
import ATL.Complexity.ATSSNSATTransfer

/-! MC-011. A single uniform indexed reduction for each fixed
polynomial-time sequential verifier. Parameters are generated from
the source word. No access to the transcript or its witnesses is
needed to produce a valid listed game. -/
namespace ATL.Complexity.ATSSequential
open Encoding ATSVerifier
variable {n a : Nat} (M : Machine n a)

def write (s k j : Nat) (w : Word) : ATSClauses.Emit.Tape :=
  let v := Family.measure w
  let b := v.out+2
  let p := Family.power b s
  let z := Family.power b k
  let h := Family.power b j
  have pos : 0 < p.out := by
    simp only [p,Family.power_eq]
    exact Nat.pow_pos (by omega)
  ATSClauses.Emit.extra (v.cost+p.cost+z.cost+h.cost+12)
    (build M h.out p.out z.out w pos)

theorem write_eq (s k j : Nat) (w : Word) :
    write M s k j w = ATSClauses.Emit.extra (4*w.length+4*(s+k+j)+20)
      (build M ((w.length+2)^j) ((w.length+2)^s) ((w.length+2)^k) w
        (Nat.pow_pos (by omega))) := by
  simp only [write,Family.measure_eq,Family.power_eq]
  congr 1
  omega

def coefficient (n a s k j : Nat) := (4*(s+k+j)+24)+factor16 n a * 2^16

theorem cost (s k j : Nat) (w : Word)
    (fit : 2*w.length+1+((w.length+2)^s+(w.length+2)^s+(w.length+2)^k) ≤ (w.length+2)^j) :
    (write M s k j w).cost ≤ coefficient n a s k j * (w.length+2)^(j*16) := by
  have l : w.length+1 ≤ ((w.length+2)^j)^16 :=
    Nat.le_trans (by omega : w.length+1 ≤ (w.length+2)^j)
      (Nat.le_self_pow (by decide) _)
  have f := Nat.le_mul_of_pos_right (4*(s+k+j)) (show 0 < ((w.length+2)^j)^16 by omega)
  rw [write_eq,coefficient,Nat.add_mul,Nat.pow_mul]
  dsimp only [ATSClauses.Emit.extra]
  refine Nat.add_le_add ?_ ?_
  · rw [Nat.add_mul]
    omega
  · exact Nat.le_trans (build_cost M _ _ _ _ _ fit) (Family.scale _ _ _ (Nat.pow_pos (by omega)))

variable {V : Language} {d : Nat}

theorem project (dec : M.DecidesWithin V (fun i => (i+2)^d)) (s k : Nat) (w : Word) :
    let j := exponent s k d
    let t := write M s k j w
    ATSSNSAT.Input.Legal t.out ∧ (ATSOnWords.Holds t.out ↔ projection V s k w) ∧
      t.out.length ≤ t.cost ∧ t.cost ≤ coefficient n a s k j * (w.length+2)^(j*16) := by
  obtain ⟨f,c⟩ := horizon s k d w.length
  refine ⟨?_,?_,(write ..).paid,cost M s k _ w f⟩
  · rw [write_eq]
    dsimp only [ATSClauses.Emit.extra]
    rw [build_eq]
    exact ⟨_,Listed.Wire.roundTrip _,ATSSNSAT.legal _ _ _⟩
  · rw [write_eq]
    dsimp only [ATSClauses.Emit.extra]
    rw [build_eq]
    exact target M _ _ _ w dec f c _

theorem reduce {L : Language} (h : Verifiable L) :
    ∃ (n a : Nat) (T : Machine n a) (s k j r : Nat), ∀ w : Word,
      let t := write T s k j w
      ATSSNSAT.Input.Legal t.out ∧ (ATSOnWords.Holds t.out ↔ L w) ∧
      t.out.length ≤ t.cost ∧ t.cost ≤ (w.length+2)^r := by
  obtain ⟨V,s,k,⟨d,u,v,T,dec⟩,ok⟩ := h
  let j := exponent s k d
  refine ⟨u,v,T,s,k,j,coefficient u v s k j + j*16,fun w => ?_⟩
  obtain ⟨z,e,b,c⟩ := project T dec s k w
  exact ⟨z,e.trans (ok w).symm,b,Nat.le_trans c (absorb_coefficient ..)⟩

end ATL.Complexity.ATSSequential
