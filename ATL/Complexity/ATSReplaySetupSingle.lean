import ATL.Complexity.ATSReplaySetupPower

/-! Exact loaded word and power on two output tracks. The polynomial
constant is independent of the degree. -/
namespace ATL.Complexity.ATSOracleTape.Setup
open Encoding ATSStack Raw

theorem marks (w : Word) : w.map (fun _ => true) = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.map_cons,ih]; rfl

theorem zero_start (w : Word) :
    (one 0).tick ((one 0).initial w) =
      atPhase (d:=0) 0 .mask {word := w, base := w.length, right := 1} := by
  apply same
  · rfl
  · intro i
    cases i <;> try rfl
    · exact List.map_id w
    · exact marks w

theorem positive_start (d : Nat) (w : Word) :
    (one (d+1)).Path ((one (d+1)).initial w) 2
      (meter (Fin.last d) w [] .scale (w.length+2) 0 1 0 0) := by
  let m := atPhase (Fin.last d) .header {word := w,base := w.length+1,left := 1}
  have a : (one (d+1)).tick ((one (d+1)).initial w) = m := by
    apply same
    · rfl
    · intro i
      cases i <;> try rfl
      · exact List.map_id w
      · exact congrArg (List.cons true) (marks w)
  refine (Program.Path.step a).trans (Program.Path.step ?_)
  apply same; rfl; intro i; cases i <;> rfl

def Ready (e : Nat) (w : Word) (x : Frame (e-1)) :=
  (one e).answer x.control = some true ∧ x.stacks .word = w ∧
  x.stacks .right = List.replicate ((w.length+2)^e) true

theorem single (e : Nat) (w : Word) :
    ∃ t ≤ 12*(w.length+2)^e, Ready e w ((one e).run w t) := by
  cases e with
  | zero =>
    refine ⟨1,by simp,?_⟩
    rw [Program.run,Program.run,zero_start]
    exact ⟨rfl,rfl,rfl⟩
  | succ d =>
    have p := power_path w [] (w.length+2) d rfl (Fin.last d) rfl 0 (Nat.zero_add _)
    rw [Nat.pow_zero] at p
    obtain ⟨t,l,j⟩ := p
    have q := lift_run _ _ _ (by exact True.intro) rfl rfl j
    have a := (positive_start d w).trans (show (one (d+1)).Path _ t _ from ⟨t,Nat.le_refl _,q⟩)
    obtain ⟨i,h,r⟩ := a
    rw [Program.runFrom_initial] at r
    have g : 0 < (w.length+2)^(d+1) := Nat.pow_pos (by omega)
    refine ⟨i,by omega,?_⟩
    rw [r]
    exact ⟨rfl,rfl,rfl⟩

end ATL.Complexity.ATSOracleTape.Setup
