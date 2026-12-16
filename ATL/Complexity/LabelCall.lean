import ATL.Complexity.LabelReturn

/-! The two implementations publish the same row and stack slot.
The flat call checks a larger address bound. -/
namespace ATL.Complexity.LabelCall
open Encoding IndexMemory WordPath EndpointDirectory
open Instructions (Op)
variable {k q p : Nat} (d : Data q p) (m : Nat) (u : IndexKernel.Input)
  (os : Array (Op k p)) (s : RegionProgram.State) (b : Bank) (a : Fin p)

def limit (q p n : Nat) := BooleanDispatch.limit q n + q*p

def bank (flat : Bool) :=
  if flat then b else BooleanDispatch.column d (Op.atom (k := k) a)

def cap (flat : Bool) (q p n : Nat) :=
  if flat then limit q p n else BooleanDispatch.limit q n

theorem call (flat : Bool) (h : LabelBank.Holds d.labels b)
    (ok : (RegionProgram.machine d m u os).legal (os.size*q+os.size) s) :
    let r := bank (k := k) d b a flat
    let cpu := LabelCode.cpu flat q p a.val s
    ∃ z, Path cpu (cap flat q p os.size) (LabelCode.start s r) (LabelCode.time flat q) z ∧
      cpu.halt z = true ∧ BooleanReturn.output z =
        RegionInstruction.step d m u s.row s.mem (Op.atom (k := k) a) := by
  have lt : s.row < os.size := ok.1
  have space := Nat.mul_le_mul_right q lt
  rw [Nat.succ_mul] at space
  have le : os.size*q+os.size+1 ≤ cap flat q p os.size := by
    cases flat <;> simp [cap,limit,BooleanDispatch.limit]
  have v : LabelCode.Ready flat q p a.val s (bank (k := k) d b a flat)
      (fun i : Fin q => d.labels[i.val][a.val]) (cap flat q p os.size) := by
    refine ⟨a.isLt,ok.2.2.1,by omega,by omega,?_,?_⟩
    · intro e; rw [e]; simp [cap,limit]
    · intro i
      cases flat with
      | false => simp [bank,LabelCode.position,BooleanDispatch.column,i.isLt]
      | true => exact h i a
  obtain ⟨z,t,g,e⟩ := LabelReturn.path v
  exact ⟨z,t,g,e⟩

end ATL.Complexity.LabelCall
