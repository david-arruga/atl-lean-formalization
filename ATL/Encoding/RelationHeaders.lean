import ATL.Encoding.RelationRows

namespace ATL.Encoding.Listed.Relation.Reader
open ScanCost

theorem positive_eq (w : Word) : (Field.positive.run w).1 = Block.readPositive w := rfl

theorem atoms (k : Nat) (w : Word) (o : Logs) :
    Reads (w.length+1) (.atoms k 0) w o .left Field.positive
      (fun p => .states ⟨.left,k,p.val⟩ 0) := by
  have a := unaryRun .left (.atoms k)
    (fun p => if p = 0 then none else some (.states ⟨.left,k,p⟩ 0))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (by intro n w o; cases n <;> rfl) w o
  unfold Reads
  rw [positive_eq,Block.readPositive]
  cases e : readHeader w with
  | none => rw [e] at a; exact a
  | some v =>
    obtain ⟨p,t⟩ := v
    rw [e] at a
    cases p <;> exact a

def afterStates (e : Env) (q : Block.Positive) : PC := .build e (q.val-1) 1 []

theorem states (e : Env) (w : Word) (o : Logs) :
    Reads (w.length+1) (.states e 0) w o e.side Field.positive (afterStates e) := by
  have a := unaryRun e.side (.states e)
    (fun q => if q = 0 then none else some (.build e (q-1) 1 []))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (by intro n w o; cases n <;> rfl) w o
  unfold Reads
  rw [positive_eq,Block.readPositive]
  cases t : readHeader w with
  | none => rw [t] at a; exact a
  | some v =>
    obtain ⟨q,u⟩ := v
    rw [t] at a
    cases q <;> exact a

/-- Exhaustion of the allowance on a one bit is a terminal rejection.
No tail parsing or profile enumeration occurs on that path. -/
theorem fuelRun (K i : Nat) (w : Word) (o : Logs) :
    Trace (w.length+1) (atPC (.players K i) w o)
      (afterHeader .left (fun n =>
        if n ≤ K ∧ 0 < i+n then some (.atoms (i+n) 0) else none) o (readHeader w)) := by
  induction w generalizing K i o with
  | nil => cases K <;> exact Trace.one rfl
  | cons b w ih =>
    cases b with
    | false =>
      cases i <;> cases K <;> simp [readHeader,afterHeader] <;>
        exact (Trace.one rfl).more (by omega)
    | true =>
      cases K with
      | zero =>
        rw [readHeader]
        cases readHeader w <;> simp [afterHeader] <;>
          exact (Trace.one rfl).more (by omega)
      | succ K =>
        apply Trace.next (t := atPC (.players K (i+1)) w (save .left [true] o)) rfl
        have h := ih K (i+1) (save .left [true] o)
        rw [readHeader]
        cases e : readHeader w with
        | none => rw [e] at h; exact h
        | some v =>
          obtain ⟨n,t⟩ := v
          rw [e] at h
          simp only [Option.map_some,afterHeader,Nat.succ_le_succ_iff,
            show i+(n+1) = i+1+n by omega,
            show putHeader (n+1) [] = [true] ++ putHeader n [] from rfl,save_append]
          exact h

def allowed (K : Nat) (v : Block.Positive × Word) := decide (v.1.val ≤ K)

theorem players (K : Nat) (w : Word) (o : Logs) :
    Trace (w.length+1) (atPC (.players K 0) w o)
      (target Field.positive .left (fun k => .atoms k.val 0) o
        ((Field.positive.run w).1.filter (allowed K))) := by
  have a := fuelRun K 0 w o
  rw [positive_eq,Block.readPositive]
  cases e : readHeader w with
  | none => rw [e] at a; exact a
  | some v =>
    obtain ⟨k,u⟩ := v
    rw [e] at a
    cases k with
    | zero => simpa [afterHeader,target] using a
    | succ k =>
      by_cases h : k+1 ≤ K <;>
        simp [afterHeader,Option.filter,allowed,h,bind,target,Field.positive,Block.positive] at a ⊢ <;>
        exact a

end ATL.Encoding.Listed.Relation.Reader
