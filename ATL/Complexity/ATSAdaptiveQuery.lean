import ATL.Complexity.ATSWitness
import ATL.Complexity.ATSReplayPrefix

/-! A polynomial-time verifier for an arbitrary bounded projection may use
all lengths up to its per-query bound. Keep that local test even when the
whole transcript would leave more room. -/
namespace ATL.Complexity.ATSOracleTape.Adaptive
open Encoding ATSVerifier.Family
variable {m c : Nat} (M : Machine m c) (e k : Nat) {V : Language}

def accept (u : Word) : Bool := (M.observe u ((u.length+2)^e)).getD false

def check (q z : Word) : Bool :=
  match Witness.parse k q z with
  | none => false
  | some w => accept M e (pair q w)

theorem parse_length {k : Nat} {q z w : Word} (h : Witness.parse k q z = some w) :
    w.length ≤ z.length := by
  simp only [Witness.parse,bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨n,u⟩,a,b⟩ := h
  split at b
  · cases b
    dsimp only
    rw [(readHeader_iff ..).mp a,putHeader_length,List.length_take]
    omega
  · contradiction

theorem pair_size {k : Nat} {q z w : Word} (h : Witness.parse k q z = some w) :
    (pair q w).length + 2 ≤ (q.length+z.length+2)^2 := by
  have := parse_length h
  rw [pair,putHeader_length,List.length_append,Nat.pow_two,Nat.add_mul,Nat.mul_add]
  omega

variable (dec : M.DecidesWithin V (fun n => (n+2)^e))
include dec

theorem accept_iff (u : Word) : accept M e u = true ↔ V u := by
  have h := dec.accepts u (Nat.le_refl _)
  unfold accept
  rw [← h]
  cases M.observe u ((u.length+2)^e) <;> simp

theorem checked (q : Word) (B : Nat) (room : 2*(q.length+2)^k+1 ≤ B) :
    Bounded.projection V k q ↔ ∃ z : Word, z.length = B ∧ check M e k q z = true := by
  constructor
  · rintro ⟨w,l,yes⟩
    let tail := List.replicate (B-(2*w.length+1)) false
    refine ⟨putHeader w.length (w ++ tail),?_,?_⟩
    · simp only [putHeader_length,List.length_append,tail,List.length_replicate]
      omega
    · rw [check,Witness.complete k q w tail l]
      exact (accept_iff M e dec _).mpr yes
  · rintro ⟨z,_,h⟩
    unfold check at h
    split at h
    · contradiction
    · rename_i w a
      exact ⟨w,Witness.sound a,(accept_iff M e dec _).mp h⟩

end ATL.Complexity.ATSOracleTape.Adaptive
