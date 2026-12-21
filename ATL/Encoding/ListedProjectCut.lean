import ATL.Encoding.ListedProjectPhysical

namespace ATL.Encoding.Listed.Wire.Pull.Project.Cut
open Forward
open Forward.Stack (top idle)
variable {k p q : Nat}

/-! Stop the preparation pass at the end of the last menu, before it
begins restoring bits. Archive and dense arities are then both available. -/
open Prep (Mode State)

def retiring : Mode → Prop
  | .fetch (.rewind _) | .fetch (.done _) | .done => True
  | _ => False

theorem stays (x : State) (n : Nat) (h : retiring x.pc) :
    retiring (Prep.drive n x).pc := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    apply ih (Local.step Prep.prog x)
    rcases x with ⟨p,s⟩
    cases p with
    | done => trivial
    | header => contradiction
    | fetch p =>
      cases p <;> try contradiction
      · cases d : s.left.head? <;>
          simp [Local.step,Prep.prog,Prep.advance,Prep.call,rule,
            Batch.narrow,top,d,retiring]
      · cases d : s.right.head? <;> simp [Local.step,Prep.prog,Prep.advance,top,d,retiring]

def advance (m : Mode) (s : Stack.Bank Cell) :=
  if m == .fetch .load && s.size.isNone && s.pending.isNone then (.done,idle)
  else Prep.advance m s

def prog : Local.Program Mode := ⟨advance,Prep.prog.final⟩

theorem same (x : State) (n : Nat) (e : (Prep.drive n x).pc = .fetch .load) :
    Local.run prog n x = Prep.drive n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have step : Local.step prog x = Local.step Prep.prog x := by
      have f : (x.pc == .fetch .load && x.data.size.head?.isNone &&
          x.data.pending.head?.isNone) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp at h
        obtain ⟨⟨a,b⟩,c⟩ := h
        have r : retiring (Local.step Prep.prog x).pc := by
          simp [Local.step,Prep.prog,Prep.advance,Prep.call,rule,Batch.narrow,top,a,b,c,retiring]
        have g := stays _ n r
        change retiring (Prep.drive (n+1) x).pc at g
        rw [e] at g
        contradiction
      simp only [Local.step,prog,advance,top,f,Bool.false_eq_true,if_false]
      rfl
    rw [Local.run,step]
    exact ih _ e

def finish (r : Row k p q) (w : Word) :=
  Prep.atPC .done (store q w (push (Batch.menus r) []) [] [] [] 0)
    (push (MenuControl.input r.menus) []) []

def time (r : Row k p q) := Prep.fees r (List.finRange k)+1

theorem first (r : Row k p q) (w : Word) :
    let a := Prep.boot k q (Batch.menus r ++ w) []
    Local.run prog (time r) a = finish r w ∧
    ∀ n, prog.final (Local.run prog n a).pc = true ↔ time r ≤ n := by
  have t := Prep.walk r (List.finRange k) w [] [] []
  rw [List.length_finRange,Prep.exactInput] at t
  exact Forward.Local.halt prog ((same _ _ (congrArg Local.State.pc t)).trans t) rfl rfl rfl

end ATL.Encoding.Listed.Wire.Pull.Project.Cut
