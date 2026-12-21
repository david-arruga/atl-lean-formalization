import ATL.Encoding.RelationIndex

namespace ATL.Encoding.Listed.Relation.Reader
open ScanCost

variable {α : Type}

def manyTarget (f : Field α) (a : Port) (p : PC) (o : Logs) :
    Option (List α × Word) → State
  | none => none
  | some (xs,r) => atPC p r (save a (xs.flatMap f.bits) o)

/-- A counted loop. The second index records how many unary marks
have been set aside for restoration, if the caller needs them. -/
theorem repeatRun (f : Field α) (a : Port) (loop body : Nat → Nat → PC) (B C : Nat)
    (enter : ∀ n i w o, tick (atPC (loop (n+1) i) w o) = atPC (body n (i+1)) w o)
    (work : ∀ n i w o, List.length w ≤ B →
      Reads C (body n i) w o a f (fun _ => loop n i))
    (n i : Nat) (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Trace (n*(C+1)) (atPC (loop n i) w o)
      (manyTarget f a (loop 0 (i+n)) o (f.readN n w).1) := by
  induction n generalizing w o i with
  | zero =>
    simp only [Field.readN,success,manyTarget,List.flatMap_nil,save_nil]
    exact Trace.refl _ _
  | succ n ih =>
    rw [Nat.succ_mul,show n*(C+1)+(C+1) = C+n*(C+1)+1 by omega,
      Field.readN,erase,show i+n.succ = i+1+n by omega]
    apply Trace.next (enter ..)
    apply bindRead (work n (i+1) w o hw)
    · intro e; rw [e]; rfl
    intro x r e
    have := suffix hw e
    have h := ih (i+1) r (save a (f.bits x) o) (by omega)
    rw [e,Option.bind_some,erase]
    dsimp only
    cases t : (f.readN n r).1 with
    | none => rw [t] at h; exact h
    | some v =>
      obtain ⟨xs,u⟩ := v
      rw [t] at h
      simp only [Option.bind_some,success,manyTarget,List.flatMap_cons,save_append]
      exact h

theorem directoryTarget (f : Field α) (a : Port) (p : PC) (o : Logs) (n : Nat) (w : Word) :
    target (f.directory n) a (fun _ => p) o ((f.directory n).run w).1 =
      manyTarget f a p o (f.readN n w).1 := by
  simp only [Field.directory,erase]
  cases e : (f.readN n w).1 with
  | none => rfl
  | some v =>
    obtain ⟨xs,u⟩ := v
    have h := (f.readN_iff ..).mp e
    simp only [Option.bind_some,dif_pos h.1,success,target,manyTarget]
    have eq := congrArg (fun ys => ys.flatMap f.bits) (Field.map_pack xs h.1)
    simpa only [List.flatMap_map] using congrArg (fun v => atPC p u (save a v o)) eq

def afterHeader (a : Port) (exit : Nat → Option PC) (o : Logs) :
    Option (Nat × Word) → State
  | none => none
  | some (n,u) => (exit n).map fun p => (p,u,save a (putHeader n []) o)

theorem unaryRun (a : Port) (start : Nat → PC) (exit : Nat → Option PC)
    (missing : ∀ n o, tick (atPC (start n) [] o) = none)
    (advance : ∀ n w o, tick (atPC (start n) (true::w) o) =
      atPC (start (n+1)) w (save a [true] o))
    (endBit : ∀ n w o, tick (atPC (start n) (false::w) o) =
      (exit n).map fun p => (p,w,save a [false] o))
    (w : Word) (o : Logs) :
    Trace (w.length+1) (atPC (start 0) w o) (afterHeader a exit o (readHeader w)) := by
  suffices ∀ i w o, Trace (List.length w+1) (atPC (start i) w o)
      (afterHeader a (fun n => exit (i+n)) o (readHeader w)) by
    simpa using this 0 w o
  intro i u l
  induction u generalizing i l with
  | nil => exact Trace.one (missing ..)
  | cons b u ih =>
    cases b with
    | false => exact (Trace.one (endBit ..)).more (by omega)
    | true =>
      apply Trace.next (advance ..)
      have h := ih (i+1) (save a [true] l)
      rw [readHeader]
      cases e : readHeader u with
      | none => rw [e] at h; exact h
      | some v =>
        obtain ⟨n,t⟩ := v
        rw [e] at h
        simp only [Option.map_some,afterHeader,show i+(n+1) = i+1+n by omega,
          show putHeader (n+1) [] = [true] ++ putHeader n [] from rfl,save_append]
        exact h

end ATL.Encoding.Listed.Relation.Reader
