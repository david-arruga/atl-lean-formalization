import ATL.Encoding.RelationCircuit

namespace ATL.Encoding.Listed.Relation.VM
open RelationCheck Forward

variable {q r p : Nat} (X : Table q p) (Y : Table r p) (back : Bool)

def startBits := stage Empty.elim (seed X Y)
def startTime := ticks Empty.elim (seed X Y) 0
def cycleBits := stage addr (sweep X Y back)
def cycleTime := ticks addr (sweep X Y back) (q*r)

theorem initialRun (w : Word) :
    run (startTime X Y) (ready (startBits X Y ++ w) [] [] []) =
      ready w (memory (compute X Y back 0)) [] [] := by
  have g := stageRun (α := Empty) Empty.elim Empty.elim [] (fun i => nomatch i) (seed X Y) w
  rw [seed_eq X Y back] at g
  exact g

theorem cycleRun (n : Nat) (w : Word) :
    run (cycleTime X Y back)
      (ready (cycleBits X Y back ++ w) (memory (compute X Y back n)) [] []) =
      ready w (memory (compute X Y back (n+1))) [] [] := by
  have g := stageRun addr _ _ (address (compute X Y back n)) (sweep X Y back) w
  rw [memory_size,sweep_eq] at g
  exact g

def rounds : Nat → Word
  | 0 => startBits X Y
  | n+1 => rounds n ++ cycleBits X Y back

def duration (n : Nat) := startTime X Y+n*cycleTime X Y back

theorem roundsRun (n : Nat) (w : Word) :
    run (duration X Y back n) (ready (rounds X Y back n ++ w) [] [] []) =
      ready w (memory (compute X Y back n)) [] [] := by
  induction n generalizing w with
  | zero =>
    rw [duration,Nat.zero_mul,Nat.add_zero,rounds]
    exact initialRun ..
  | succ n ih =>
    rw [duration,Nat.succ_mul,← Nat.add_assoc,rounds,List.append_assoc]
    exact join (ih _) (cycleRun X Y back n w)

variable (s : Fin q) (t : Fin r)

def program := rounds X Y back (q*r) ++ (false::putHeader (addr (s,t)) [])
def time := duration X Y back (q*r)+(2*addr (s,t)+3)+1
def boot := ready (program X Y back s t) [] [] []
def out := state .done [] (memory (compute X Y back (q*r))) [] [] [answer X Y back s t]

theorem first :
    run (time X Y back s t) (boot X Y back s t) = out X Y back s t ∧
    ∀ n, prog.final (run n (boot X Y back s t)).pc = true ↔ time X Y back s t ≤ n := by
  have h := roundsRun X Y back (q*r) (false::putHeader (addr (s,t)) [])
  have g := lookup [] _ [] [] _ _ (address (compute X Y back (q*r)) (s,t))
  exact Local.halt prog (join h g) rfl rfl rfl

theorem physical :
    let a := Local.install (boot X Y back s t)
    let T := 2*time X Y back s t
    Local.after prog T a = Local.install (out X Y back s t) ∧
    (∀ n, Local.stopped prog (Local.after prog n a).phase = true ↔ T ≤ n) ∧
    (Local.after prog T a).tapes.bits = Physical.place [answer X Y back s t] := by
  obtain ⟨eq,h⟩ := Local.physical prog (first X Y back s t)
  exact ⟨eq,h,by rw [eq]; rfl⟩

end ATL.Encoding.Listed.Relation.VM
