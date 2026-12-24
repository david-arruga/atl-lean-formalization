import ATL.Encoding.ArrivalCommonRadixCompilerSetup

namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open MenuControl
variable (x : GameInput) (u : Word)

theorem volume : Prime.total x = x.game.copies.length := congrArg Subtype.val (Slices.capacity_eq x)

theorem restored : directory x u = Source.later x (Driver.states x) u := by
  simp only [directory,Bare.rows,Slices.parts,List.flatMap_map,Source.later,Driver.states]
  rfl

def seed := Extract.init .seed (directory x u) x.players.val x.atoms.val
  x.states.val (indexWidth x.states.val) (indexWidth (Prime.total x)) 0 0
def generate := x.states.val+1 + Driver.steps x + 1

variable (g : Bare.Game)

theorem commands :
    let a := Bare.attach g
    Local.run Extract.prog (generate a) (seed a u) = Extract.result g u ∧
    ∀ j, Extract.prog.final (Local.run Extract.prog j (seed a u)).pc = true ↔ generate a ≤ j := by
  intro a
  apply Local.halt Extract.prog (y := Extract.directory (Driver.result a u))
  · rw [seed,Local.add,Extract.seed,Nat.zero_add,volume,restored]
    exact Local.segment _ _ _ Extract.directoryStep (Driver.complete a u)
  · rfl
  · rfl
  · rfl

def emit := generate (Bare.attach g) +
  (Join.handoff g + RadixRow.steps (Source.allRows (Bare.attach g))) + 1

theorem joined :
    let z := entry (Bare.attach g) u
    Local.run Join.prog (emit g) z = Join.result u (Source.dictionaryBits g) ∧
    ∀ j, Join.prog.final (Local.run Join.prog j z).pc = true ↔ emit g ≤ j := by
  intro z
  apply Local.halt Join.prog (y := Join.second u (RadixRow.result (Source.dictionaryBits g)))
  · have h := Join.simulate u ⟨0,rfl⟩ (RadixRow.complete (Source.allRows (Bare.attach g)))
    rw [Source.dictionary_eq] at h
    change Local.run Join.prog _ (Join.first (seed (Bare.attach g) u)) = _
    rw [Local.add,Local.segment _ _ _ Join.firstStep (commands u g),Local.add,
      Join.transfer,h]
  · rfl
  · rfl
  · rfl

def buffer (q : PC) (o t r v : Word) : State :=
  ⟨q,back (Join.result r v).data o t []⟩

theorem emitted :
    let a := Bare.attach g
    run (emit g+1) (staged a u) =
      buffer .targets (push (Preamble.output a) []) (saved a) u (Source.dictionaryBits g) := by
  intro a
  rw [add (emit g),staged,segment _ _ (dictionaryStep _ _) (joined u g)]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
