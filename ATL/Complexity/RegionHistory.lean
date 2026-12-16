import ATL.Complexity.RegionAddress

/-! Every completed row contains canonical bits, including dead rows.
The statement allows arbitrary initial contents beyond the prefix. -/
namespace ATL.Complexity.RegionHistory
open Encoding EndpointDirectory RegionBank WordPath RegionProgram
open Instructions (Op)
variable {q k p : Nat}

def Bits (q : Nat) (z : State) :=
  ∀ j, j < z.row*q → z.mem.bits j ≤ 1

theorem write (q r : Nat) (v : Mem) (f : Fin q → Bool) (h : Bits q ⟨r,v⟩) :
    ∀ j, j < (r+1)*q → RegionBank.write r f v.bits j ≤ 1 := by
  obtain ⟨_,e,g⟩ := RegionBank.path r f v.bits (r+1) (Nat.lt_succ_self _)
  intro j hj
  by_cases l : j < r*q
  · rw [g _ (.inl l)]
    exact h j l
  · rw [Nat.succ_mul] at hj
    let i : Fin q := ⟨j-r*q,by omega⟩
    have eq := e i
    rw [show r*q+i.val = j by unfold i; dsimp; omega] at eq
    rw [eq]
    cases f i <;> decide

variable (d : Data q p) (m : Nat) (u : IndexKernel.Input) (os : Array (Op k p))
theorem preserved {B n : Nat} {s t : State}
    (path : Path (machine d m u os) B s n t) (h : Bits q s) : Bits q t := by
  induction path with
  | refl => exact h
  | @step z y n live ok _ ih =>
    apply ih
    have lt : z.row < os.size := ok.1
    simp only [machine,dif_pos lt]
    exact write q z.row z.mem (RegionInstruction.value
      (RegionInstruction.compute d m u z.mem os[z.row])) h

theorem initial (ids bits : IndexMemory.Bank) :
    Bits q (RegionRoot.init ids bits) := by simp [Bits,RegionRoot.init]

end ATL.Complexity.RegionHistory
