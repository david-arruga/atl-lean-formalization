import ATL.Encoding.ArrivalCommonRadixCompilerDirectory

namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open MenuControl
variable (o t u v : Word)

theorem targets :
    run (t.length+1) (buffer .targets o t u v) =
      buffer .initial o [] u (push t v) := by
  induction t generalizing v with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons,run]
    change run (t.length+1) (buffer .targets o t u (b::v)) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem initial :
    run o.length (buffer .initial o [] u v) =
      buffer .initial [] [] u (push o v) := by
  induction o generalizing v with
  | nil => rfl
  | cons b o ih =>
    rw [List.length_cons,run]
    change run o.length (buffer .initial o [] u (b::v)) = _
    rw [ih]
    simp [push,List.append_assoc]

variable (g : Bare.Game)

def assemble := (Front.targets (Bare.attach g)).length+1 + (Preamble.output (Bare.attach g)).length
def steps := (setup (Bare.attach g) + ((emit g+1) + assemble g)) + 1
def result := buffer .done [] [] u (encode (compact g))

theorem input : Bare.bits g = Bare.source (Bare.attach g) := (Bare.inputBits (Bare.attach g)).symm

theorem word :
    Preamble.output (Bare.attach g) ++ Front.targets (Bare.attach g) ++ Source.dictionaryBits g =
      encode (compact g) := by
  rw [← Front.factor]
  rfl

theorem before :
    run (setup (Bare.attach g) + ((emit g+1) + assemble g)) (boot (Bare.bits g ++ u)) =
      buffer .initial [] [] u (encode (compact g)) := by
  rw [input,add,prepared,add,emitted,assemble,add]
  have h := targets (push (Preamble.output (Bare.attach g)) []) (saved (Bare.attach g)) u
    (Source.dictionaryBits g)
  have f := initial (push (Preamble.output (Bare.attach g)) []) u
    (push (saved (Bare.attach g)) (Source.dictionaryBits g))
  simp only [saved,push,List.append_nil,List.length_reverse,List.reverse_reverse] at h f ⊢
  rw [h,f,← List.append_assoc,word]

theorem complete :
    run (steps g) (boot (Bare.bits g ++ u)) = result u g ∧
    ∀ j, (run j (boot (Bare.bits g ++ u))).pc = .done ↔ steps g ≤ j := by
  let t := setup (Bare.attach g) + ((emit g+1) + assemble g)
  have pre := before u g
  have g' : run (t+1) (boot (Bare.bits g ++ u)) = result u g := by
    rw [add t,pre]
    rfl
  change _ ∧ ∀ j, _ ↔ t+1 ≤ j
  refine ⟨g',fun j => ⟨?_,?_⟩⟩
  · intro h
    apply Classical.byContradiction
    intro late
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
    change run t _ = _ at pre
    rw [e,add,fixed h] at pre
    rw [pre] at h
    contradiction
  · intro le
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le le
    rw [e,add,g',fixed (by rfl)]
    rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
