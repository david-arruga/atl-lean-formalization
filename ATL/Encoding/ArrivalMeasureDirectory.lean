import ATL.Encoding.ArrivalMeasureLayers

/-! Reprice the very same directory computation by model components.
The counters and row bounds here never use the length of the full word. -/
namespace ATL.Encoding.Listed.Forward.Measure
open Slices Wire.Pull.Header

def report (x : GameInput) :=
  Tape.directory (Prime.total x) (build x.states.val) (parts x)

theorem charges (x : GameInput) :
    (report x).written ≤ 4*(units x)^2 ∧ (report x).visits ≤ 6*(units x)^3 := by
  have fit (r) (h : r ∈ parts x) : choices r.menus ≤ units x := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    exact localChoices x s
  have g := Tape.aggregate _ x.states.val _ (parts x) (Nat.le_refl _) fit (widths x).2
  rw [volume] at g
  unfold report Prime.total
  rw [capacity_eq,states]
  have f := (scale x).2.2.1
  rw [Nat.pow_succ _ 2,Nat.pow_two,← Nat.mul_assoc 4,← Nat.mul_assoc 6,← Nat.mul_assoc 6]
  exact ⟨Nat.le_trans g.1 (by rw [Nat.mul_comm x.game.transitionCount]; exact Nat.mul_le_mul_left _ f),
    Nat.le_trans g.2 (by rw [Nat.mul_comm x.game.transitionCount]; exact Nat.mul_le_mul_left _ f)⟩

theorem fields (x : GameInput) : ((parts x).map RowMachine.fields).sum ≤ 3*mass x := by
  simp only [parts,List.map_map,Function.comp_def,mass]
  generalize List.finRange x.states.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (RowMachine.fields_le _) ih

theorem directory (x : GameInput) :
    let B := units x
    RowMachine.elapsed (Prime.total x) x.states.val (parts x) ≤ 132*B^3+55*B^2+13*B := by
  have f := fields x
  have r := bound x
  have q := (scale x).2.1
  have e := layers x
  have l : (parts x).length = x.states.val := by simp [parts]
  have h := Ticket.directory (Prime.total x) x.states.val (parts x) (Nat.le_refl _)
  have g := (MenuControl.sandwich (Prime.total x) x.states.val (parts x) (Nat.le_refl _)).2
  obtain ⟨a,b⟩ := charges x
  unfold report at a b
  rw [RowMachine.split]
  dsimp only at *
  omega

theorem feed (x : GameInput) :
    let B := units x
    Feed.time x ≤ 176*B^3+55*B^2+22*B+1 := by
  have a := (scans x).2
  have b := factor x
  have c := (scale x).2.1
  have d := directory x
  unfold Prime.total at a d
  unfold Feed.time
  dsimp only at *
  omega

end ATL.Encoding.Listed.Forward.Measure
