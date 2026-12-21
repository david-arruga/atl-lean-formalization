import ATL.Encoding.ArrivalRowCalls

/-! No garbage crosses a row boundary. Leave the address, fixed
width and growing output in their original positions. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Stack

def clearing (c w a o : Word) : State :=
  ⟨.clear,⟨{ uniform [] with player := a },[],c,[],w,o⟩⟩

def done (c w o : Word) : State :=
  ⟨.done,⟨uniform [],[],c,[],w,o⟩⟩

theorem erase (cache c w a o : Word) :
    run (cache.length+1) (cleanup cache c w a o) = clearing c w a o := by
  induction cache with
  | nil => rfl
  | cons b cache ih => exact ih

theorem clear (a c w o : Word) :
    run a.length (clearing c w a o) = clearing c w [] o := by
  induction a with
  | nil => rfl
  | cons b a ih => exact ih

theorem erase_all (cache c w o : Word) (k : Nat) :
    run (cache.length+1+k) (cleanup cache c w (unary k) o) = clearing c w [] o := by
  rw [add,erase]
  have h := clear (unary k) c w o
  rw [unary_length] at h
  exact h

end ATL.Encoding.Listed.Forward.RowMachine
