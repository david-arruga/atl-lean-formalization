import ATL.Encoding.ArrivalGateControl

/-! The guard owns the input exclusively until its first halt. Successful
validation must restore both the head and the original tape. -/
namespace ATL.Encoding.Listed.Forward.Gate
open Complexity
variable {n a : Nat} (M : Machine n a)

def gate (w : Word) (t : Nat) : System n a := ⟨.check,M.run w t,loaded []⟩

theorem advance {w : Word} {t : Nat} {b : Bool} (h : M.FirstHalt w t b) (i : Nat)
    (le : i ≤ t) : run M i (start M w) = gate M w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : M.answer (M.run w i).control = none := h.2 _ le
    rw [add M i,ih (by omega)]
    simp only [run,tick,gate,e]
    rfl

theorem reject {w : Word} {t : Nat} (h : M.FirstHalt w t false) :
    run M (t+1) (start M w) = ⟨.reject,M.run w t,loaded []⟩ := by
  have e : M.answer (M.run w t).control = some false := h.1
  rw [add M t,advance M h t (Nat.le_refl _)]
  simp only [gate,run,tick,e]

def atHead (q : Fin n) (w : Word) (i : Int) : Config n a :=
  ⟨q,i,Machine.initialTape w⟩

theorem accept {w : Word} {t : Nat} (h : M.FirstHalt w t true)
    (back : (M.run w t).head = 0 ∧ (M.run w t).tape = Machine.initialTape w) :
    run M (t+1) (start M w) = ⟨.seek,atHead (M.run w t).control w 0,loaded []⟩ := by
  have e : M.answer (M.run w t).control = some true := h.1
  rw [add M t,advance M h t (Nat.le_refl _)]
  simp only [gate,run,tick,e]
  have z : M.run w t = atHead (M.run w t).control w 0 := by
    conv => lhs; rw [← show Config.mk (M.run w t).control (M.run w t).head (M.run w t).tape =
      M.run w t from rfl,back.1,back.2]
    rfl
  exact congrArg (fun c => System.mk .seek c (loaded [])) z

end ATL.Encoding.Listed.Forward.Gate
