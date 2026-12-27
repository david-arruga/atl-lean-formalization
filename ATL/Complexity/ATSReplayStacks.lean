import ATL.Complexity.ATSReplayControl

/-! Concrete stack encodings and simulation of the three work-tape motions. -/
namespace ATL.Complexity.ATSOracleTape.Engine
open Encoding ATSStack
variable {n a : Nat} (T : Table n a)

abbrev Store (n a : Nat) := ATSStack.State (Control n a) Track (Symbol a)

def pack (u : Control n a) (l r : List (Symbol a)) (t : Nat)
    (prior z back q : Word) : Store n a :=
  ⟨u,fun
    | .left => l
    | .right => r
    | .fuel => List.replicate t (.input true)
    | .prior => prior.map .input
    | .cert => z.map .input
    | .back => back.map .input
    | .query => q.map .input⟩

def ready (y : Frame n a) (t : Nat) (prior z : Word) :=
  pack (.run y.control y.cells.here) y.cells.left y.cells.right t prior z y.back []

def loaded (w : Word) (t : Nat) (prior z : Word) : Store n a :=
  pack .boot [] (w.map .input) t prior z [] []

theorem peek (l : List (Symbol a)) : l.head?.getD .blank = Cells.atDepth l 0 := by
  cases l <;> rfl

theorem boot (w : Word) (t : Nat) (prior z : Word) :
    (program T).tick (loaded w t prior z) = ready (Frame.initial T w) t prior z := by
  simp only [Program.tick,program,answer,loaded,ready,Frame.initial,pack,command,
    tops,peek,Cells.seed]
  congr 1
  funext k
  cases k <;> rfl

theorem ordinary (y : Frame n a) (t : Nat) (prior z : Word)
    (h : T.answer y.control = none) {i : Instruction n a} {o : Option Bool}
    (c : T.instruction y.control y.cells.here = .ordinary i o) :
    (program T).tick (ready y (t+1) prior z) = ready (y.move i o) t prior z := by
  simp only [Program.tick,program,answer,ready,pack,command,tops,h,c,
    List.replicate_succ,List.head?_cons,move,Frame.move,peek]
  cases i.move <;> simp only [Cells.shift] <;> congr 1 <;> funext k <;>
    cases k <;> first | rfl | cases o <;> rfl

theorem halt (y : Frame n a) (t : Nat) (prior z : Word) {b : Bool}
    (e : T.answer y.control = some b) :
    (program T).tick (ready y t prior z) =
      pack (.done b) y.cells.left y.cells.right t prior z y.back [] := by
  simp only [Program.tick,program,answer,ready,pack,command,e,still]
  rfl

theorem timeout (y : Frame n a) (prior z : Word) :
    (program T).tick (ready y 0 prior z) =
      pack (.done ((T.answer y.control).getD false)) y.cells.left y.cells.right
        0 prior z y.back [] := by
  simp only [Program.tick,program,answer,ready,pack,command,tops]
  cases T.answer y.control <;> rfl

end ATL.Complexity.ATSOracleTape.Engine
