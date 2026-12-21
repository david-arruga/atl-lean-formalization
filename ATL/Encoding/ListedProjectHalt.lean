import ATL.Encoding.ListedProjectPipe

namespace ATL.Encoding.Listed.Wire.Pull.Project.Pipe
open Forward Header
variable {k p q : Nat}

def boot (k q : Nat) (s o : Word) := prep (Prep.boot k q s o)
def finish (r : Row k p q) (w o : Word) : State :=
  ⟨.done,(Batch.finish r w o).data⟩

def time (r : Row k p q) :=
  Prep.duration r + 1 + Layer.time r.menus + 1 + Batch.duration r + 1

theorem first (r : Row k p q) (w o : Word) :
    let a := boot k q (Batch.menus r ++ w) o
    Local.run prog (time r) a = finish r w o ∧
    ∀ n, prog.final (Local.run prog n a).pc = true ↔ time r ≤ n := by
  let src := Batch.menus r ++ w
  let g := gen src o (marks (indexWidth q))
  have a := Forward.Local.segment Prep.prog prog prep prepStep (Prep.first r w o)
  have b := Forward.Local.segment Layer.prog prog g (genStep src o (marks (indexWidth q)))
    ⟨Layer.generated r.menus,Layer.first r.menus⟩
  have c := Forward.Local.segment Batch.prog prog batch batchStep (Batch.first r w o)
  have v : Local.step prog (prep (Prep.finish r w o)) =
      g (Layer.boot (MenuControl.input r.menus)) := rfl
  have u : Local.step prog (g (Layer.done (ActionBits.store r.menus))) =
      batch (Batch.start r w o) := rfl
  have z : Local.run prog (Prep.duration r + 1 + Layer.time r.menus + 1 + Batch.duration r)
      (boot k q src o) = batch (Batch.finish r w o) := by
    rw [boot,Forward.Local.add prog (_+1),Forward.Local.add prog (_+_+_),
      Forward.Local.add prog (_+1),Forward.Local.add prog (Prep.duration r),a]
    change Local.run prog _ (Local.run prog _ (Local.run prog (Layer.time r.menus) (Local.step prog (prep (Prep.finish r w o))))) = _
    rw [v,b]
    change Local.run prog (Batch.duration r) (Local.step prog (g (Layer.done (ActionBits.store r.menus)))) = _
    rw [u,c]
  exact Forward.Local.halt prog z rfl rfl rfl

theorem physical (r : Row k p q) (w o : Word) :
    let a := Local.install (boot k q (Batch.menus r ++ w) o)
    Local.after prog (2*time r) a = Local.install (finish r w o) ∧
    ∀ n, Local.stopped prog (Local.after prog n a).phase = true ↔ 2*time r ≤ n :=
  Forward.Local.physical prog (first r w o)

end ATL.Encoding.Listed.Wire.Pull.Project.Pipe
