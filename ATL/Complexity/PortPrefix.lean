import ATL.Complexity.PortStep
import ATL.Complexity.ATSReplayWiring

/-! No loading step is needed. The input is wired to one stack, all
other stacks start empty. The simulation also covers stopping at time zero. -/
namespace ATL.Complexity.StackPort
open ATSStack ATSOracleTape Transducer
variable {n a : Nat} (T : Transducer n a) {w : List Bool} {t : Nat}

def link : Track a → Option Unit
  | .inl true => some ()
  | _ => none

def start (w : List Bool) := (program T).enter link (fun _ => w)

theorem seed (w : List Bool) :
    start T w = pack T.start ⟨true,[],w⟩ (a:=a) ⟨[],.blank,[]⟩ [] := by
  unfold start Program.enter pack
  congr 1
  funext k
  rcases k with (_|_) | ⟨(_|_),j⟩ | u <;> rfl

theorem simulate (live : ∀ s < t, ¬ T.Halted w s) :
    ∃ x z, Cursor.Valid w (T.run w t).input x ∧
      Work.Valid (T.run w t).head (T.run w t).tape z ∧
      (program T).runFrom (start T w) t =
        pack (T.run w t).control x z (T.output w t) := by
  induction t with
  | zero =>
    exact ⟨_,_,⟨rfl,fun _ => rfl,rfl⟩,Work.initial,seed T w⟩
  | succ t ih =>
    obtain ⟨x,z,hx,hz,e⟩ := ih (fun s lt => live s (by omega))
    have go : T.halt (T.run w t).control = false :=
      Bool.eq_false_iff.mpr (live t (by omega))
    rw [Program.runFrom,e,Transducer.run,Transducer.output]
    exact step T _ _ _ _ hx hz go

theorem finish (h : T.FirstHalt w t) :
    let y := (program T).runFrom (start T w) t
    (program T).answer y.control = some true ∧
      y.stacks (.inr (.inr ())) = (T.output w t).reverse := by
  obtain ⟨x,z,_,_,e⟩ := simulate T h.2
  simp only [e]
  exact ⟨if_pos h.1,rfl⟩

end ATL.Complexity.StackPort
