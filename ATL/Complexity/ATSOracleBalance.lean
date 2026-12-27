import ATL.Complexity.ATSOraclePrefix

/-! MC-011 candidate. Every replay, including one with fabricated
answers, pays for emitted query bits from the original clock.
The estimate covers both possible replies at each request. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue
variable {n a : Nat} (T : Table n a)

/-- The next word and the entire reserve of either continuation
fit in the current buffer plus the remaining physical steps. -/
theorem seek_balance (i : Nat) (x : State n a) {q f} (e : seek T i x = .ask q f)
    (b : Bool) :
    q.length + (f b).1.buffer.length + (f b).2 ≤ x.buffer.length + i := by
  induction i generalizing x with
  | zero => rw [seek] at e; contradiction
  | succ i ih =>
    rw [seek] at e
    have h := one_bit T (fun _ => b) x
    cases t : issue T x with
    | halt => rw [t] at e; contradiction
    | step y =>
      rw [t] at e
      have := ih y e
      simp only [sent,tick,t] at h
      omega
    | query u g =>
      rw [t] at e
      cases e
      simp only [sent,tick,t] at h
      change q.length + (g b).buffer.length + i ≤ _
      omega

variable (budget : Nat → Nat) {p : Nat} (w : Word) (v : Fin p → Bool)

theorem balance (i : Nat) :
    (cursor T budget w v i).1.buffer.length + (cursor T budget w v i).2 ≤
      budget w.length := by
  induction i with
  | zero =>
    change 0 + budget w.length ≤ _
    simp only [Nat.zero_add,Nat.le_refl]
  | succ i ih =>
    let b := if h : i < p then v ⟨i,h⟩ else false
    let x := cursor T budget w v i
    change (advance (controller T budget) x b).1.buffer.length +
      (advance (controller T budget) x b).2 ≤ _
    rw [advance]
    cases e : (controller T budget).poll x with
    | halt => exact ih
    | ask q f =>
      have t := seek_balance T x.2 x.1 e b
      change x.1.buffer.length + x.2 ≤ _ at ih
      change (f b).1.buffer.length + (f b).2 ≤ _
      omega

theorem query_length (i : Nat) {q f}
    (e : (controller T budget).poll (cursor T budget w v i) = .ask q f) :
    q.length ≤ budget w.length := by
  have t := seek_balance T (cursor T budget w v i).2 (cursor T budget w v i).1 e false
  have h := balance T budget w v i
  omega

end ATL.Complexity.ATSOracleTape
