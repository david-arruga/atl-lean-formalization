import ATL.Complexity.ATSOrdinaryTracks

/-! A one-step simulation with an initial loading tick. No time bound
or termination hypothesis is used in the simulation. -/
namespace ATL.Complexity.ATSStack.Ordinary
open Encoding ATSOracleTape
variable {n a : Nat} (M : Machine n a)

def pack (q : Fin n) (z : Cells a) : State (Control n a) (Track a) Bool :=
  ⟨some (q,z.here),fun k => stripe (if k.1 then z.right else z.left) k.2⟩

theorem top (q : Fin n) (z : Cells a) (b : Bool) :
    topsAt (tops (pack q z).stacks) b =
      Cells.atDepth (if b then z.right else z.left) 0 :=
  read _

theorem first (w : Word) :
    (program M).run w 1 = pack M.start (Cells.seed w) := by
  let x : State (Control n a) (Track a) Bool :=
    ⟨none,fun k => stripe (if k.1 then w.map .input else []) k.2⟩
  have e : (program M).initial w = x := by
    simp only [x,Program.initial,program]
    congr 1
    funext k
    cases b : k.1 <;> simp [stripe,List.map_map,Function.comp_def,code]
  have r : topsAt (tops x.stacks) true = Cells.atDepth (a:=a) (w.map .input) 0 :=
    read _
  rw [Program.run,Program.run,e]
  simp only [Program.tick,program,command,show x.control = none by rfl,
    Option.bind_none,r,pack,Cells.seed]
  congr 1
  funext k
  cases b : k.1 <;> simp [x,edit,b,Op.act,stripe,List.map_tail]

theorem act (z : Cells a) (q : Fin n) (h : M.answer q = none) :
    (program M).tick (pack q z) =
      let i := M.transition q z.here
      pack i.target (z.shift i.write i.move) := by
  simp only [Program.tick,program,show (pack q z).control = some (q,z.here) from rfl,
    Option.bind_some,h,command,top]
  cases (M.transition q z.here).move <;>
    simp only [Cells.shift,pack,if_false,if_true,Bool.false_eq_true] <;>
    congr 1 <;> funext k <;> cases b : k.1 <;>
    simp [edit,editAt,Op.act,b,stripe,List.map_tail]

theorem run (w : Word) (t : Nat) :
    ∃ z, Cells.Covers z (M.run w t) ∧
      (program M).run w (t+1) = pack (M.run w t).control z := by
  induction t with
  | zero => exact ⟨_,Cells.seed_covers M.start w,first M w⟩
  | succ t ih =>
    obtain ⟨z,h,e⟩ := ih
    rw [Program.run,e,Machine.run]
    cases a : M.answer (M.run w t).control with
    | some b =>
      rw [M.tick_halted _ a]
      refine ⟨z,h,?_⟩
      simp only [Program.tick,program,pack,Option.bind_some,a]
    | none =>
      rw [act M _ _ a,Machine.tick,a,← h.atHead]
      exact ⟨_,Cells.shift_covers h (M.transition _ z.here),rfl⟩

theorem observe (w : Word) (t : Nat) :
    (program M).observe w (t+1) = M.observe w t := by
  obtain ⟨z,_,e⟩ := run M w t
  rw [Program.observe,e]
  rfl

end ATL.Complexity.ATSStack.Ordinary
