import ATL.Encoding.ListedProjectRow
import ATL.Encoding.ArrivalRowPhysical
import ATL.Encoding.ArrivalPilotHalt

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

theorem physical (r : Row k p q) (hk : 0 < k) (o : Word) :
    let a := Local.install (boot k q (Batch.table r) o true)
    Local.after prog (2*time r) a = Local.install (finish r o) ∧
    (∀ n, Local.stopped prog (Local.after prog n a).phase = true ↔ 2*time r ≤ n) ∧
    ((finish r o).pc.2.valid = true ↔ r.Valid) ∧
    (r.Valid → (finish r o).data.out = push (r.emit (fullProfiles r.menus)).bits o) := by
  obtain ⟨eq,h⟩ := Forward.Local.physical prog (first r hk o)
  refine ⟨eq,h,r.run_ok,fun ok => ?_⟩
  rw [← correct r hk ok]
  rfl

theorem unused :
    [true,true] ∈ hits ([] : List (List (Fin 3))) ∧
    [true,true] ∉ hits ([[0,1,2]] : List (List (Fin 3))) := by decide

theorem duplicate :
    hits ([[1,1],[0,1,1]] : List (List (Fin 3))) = [code (1 : Fin 3)] ∧
    (resolve ([[1,1],[0,1,1]] : List (List (Fin 3)))).1 = some 1 ∧
    (resolve ([[1,2],[2,1]] : List (List (Fin 3)))).1 = none := by decide

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
