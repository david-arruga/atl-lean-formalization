import ATL.Complexity.ATSAdaptiveQuery
import ATL.Complexity.ATSOrdinarySimulation
import ATL.Complexity.ATSWitnessRun
import ATL.Complexity.ATSReplayJoin

/-! Prefix the ordinary verifier by the bounded witness reader. The right
half of its tape is filled by mirrors of the prepared word. -/
namespace ATL.Complexity.ATSOracleTape.Adaptive
open Encoding ATSStack ATSVerifier.Family
variable {m c : Nat} (M : Machine m c) (k : Nat)

def decoderWire (j : Ordinary.Track c) : Option Witness.Track :=
  if j.1 then some Witness.out else none

def inspector :=
  (Witness.program k).join (Ordinary.program M) (fun _ => true) decoderWire

def startAt (m c k : Nat) (q z : Word) :=
  Program.before (Ordinary.Control m c) (decoderWire (c:=c)) (Witness.entry k q z)

theorem load (s : Stacks Witness.Track Bool) :
    (Ordinary.program M).enter decoderWire s =
      (Ordinary.program M).initial (s Witness.out) := by
  simp only [Program.enter,Program.initial,Ordinary.program]
  congr 1
  funext k
  cases h : k.1 <;> simp [Program.route,decoderWire,h]

def degree (e k : Nat) := max (Witness.exponent k) (2*e) + 2

theorem leaf_cost {q z w : Word} (h : Witness.parse k q z = some w) (e : Nat) :
    (q.length+z.length+2)^(Witness.exponent k)+1+(((pair q w).length+2)^e+1) ≤
      (q.length+z.length+2)^degree e k := by
  let N := q.length+z.length+2
  let r := max (Witness.exponent k) (2*e)
  have a : N^(Witness.exponent k) ≤ N^r :=
    Nat.pow_le_pow_right (by unfold N; omega) (Nat.le_max_left ..)
  have b : ((pair q w).length+2)^e ≤ N^r := by
    apply Nat.le_trans (Nat.pow_le_pow_left (pair_size h) e)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..)
  have g : 4*N^r ≤ N^(r+2) := by
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold N; omega : 2 ≤ N) 2)
  have f : 0 < N^r := Nat.pow_pos (by unfold N; omega)
  change N^_+1+_ ≤ N^(r+2)
  omega

variable {V : Language} {e : Nat} (dec : M.DecidesWithin V (fun n => (n+2)^e))
include dec

theorem inspect (q z : Word) :
    ∃ x, (inspector M k).Path (startAt m c k q z)
      ((q.length+z.length+2)^degree e k) x ∧
      (inspector M k).answer x.control = some (check M e k q z) := by
  obtain ⟨i,l,a⟩ := Witness.runs k q z
  let y := (Witness.program k).runFrom (Witness.entry k q z) i
  have p : (Witness.program k).Path (Witness.entry k q z)
      ((q.length+z.length+2)^Witness.exponent k) y := ⟨i,l,rfl⟩
  rw [check]
  dsimp only at a
  cases h : Witness.parse k q z with
  | none =>
    rw [h] at a
    refine ⟨_,((Witness.program k).join_path (Ordinary.program M) (fun _ => true)
      decoderWire p).mono (Nat.pow_le_pow_right (by omega) (show Witness.exponent k ≤ degree e k by unfold degree; omega)),?_⟩
    change Program.stopOrPass (fun _ => true) y.control ((Witness.program k).answer y.control) = _
    rw [show (Witness.program k).answer y.control = some false from a]
    rfl
  | some w =>
    rw [h] at a
    obtain ⟨ok,o⟩ := a
    let u := pair q w
    let t := (u.length+2)^e
    have r : (Ordinary.program M).Path
        ((Ordinary.program M).enter decoderWire y.stacks) (t+1)
        ((Ordinary.program M).run u (t+1)) := by
      rw [load,show y.stacks Witness.out = u from o]
      exact ⟨_,Nat.le_refl _,Program.runFrom_initial ..⟩
    have trace := (Witness.program k).join_continue (Ordinary.program M)
      (fun _ => true) decoderWire p ok rfl r
    refine ⟨_,trace.mono (leaf_cost k h e),?_⟩
    change (Ordinary.program M).observe u (t+1) = some ((M.observe u t).getD false)
    rw [Ordinary.observe]
    obtain ⟨b,eq,_⟩ := (M.decidesWithin_iff ..).mp dec u
    rw [show M.observe u t = some b from eq]
    rfl

end ATL.Complexity.ATSOracleTape.Adaptive
