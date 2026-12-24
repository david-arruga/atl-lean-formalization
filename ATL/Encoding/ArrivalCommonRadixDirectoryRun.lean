import ATL.Encoding.ArrivalCommonRadixBatch

/-! One physical directory run with a supplied header and register width.
The output is exactly the value returned by the independent functional
extractor, including its unconsumed suffix. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Driver

variable (x : GameInput) (u : Word)

def states := List.finRange x.states.val
def output := stream x (states x)
def steps := elapsed x (states x) + (1 + (output x).length) + 1
def boot := atRow x (Source.later x (states x) u) [] x.states.val x.states.val
def result := st .done u [] (output x) x.atoms.val x.players.val x.game.copies.length
  (indexWidth x.game.copies.length) (indexWidth x.states.val) 0 0

theorem complete :
    Local.run prog (steps x) (boot x u) = result x u ∧
    ∀ j, prog.final (Local.run prog j (boot x u)).pc = true ↔ steps x ≤ j := by
  apply Local.halt prog (y := st .reverse u [] (output x) x.atoms.val x.players.val
    x.game.copies.length (indexWidth x.game.copies.length) (indexWidth x.states.val) 0 0)
  · have h := batch x [] (states x) u [] (by simp [states])
    rw [show (states x).length = x.states.val by simp [states],
      show Source.offset x [] = x.states.val by simp [Source.offset],List.append_nil] at h
    rw [boot,Local.add,h,Local.add prog 1]
    have g := reverse u (output x).reverse [] x.atoms.val x.players.val x.game.copies.length
      (indexWidth x.game.copies.length) (indexWidth x.states.val)
    rw [List.length_reverse,List.reverse_reverse,List.append_nil] at g
    exact g
  · rfl
  · rfl
  · rfl

theorem physical :
    let z := Local.install (boot x u)
    let t := 2*steps x
    Local.after prog t z = Local.install (result x u) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j :=
  Local.physical prog (complete x u)

theorem extracted (g : Bare.Game) :
    let y := Bare.attach g
    let z := Local.install (boot y u)
    let t := 2*steps y
    Source.extract (Bare.bits g ++ u) = some ((result y u).data.dst,(result y u).data.menu) ∧
    Local.after prog t z = Local.install (result y u) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j :=
  ⟨Source.extract_eq g u,physical (Bare.attach g) u⟩

end ATL.Encoding.Listed.Forward.Common.Restricted.Driver
