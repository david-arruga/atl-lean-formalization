import ATL.Encoding.ArrivalGateSeek

/-! Load the validated word without a global tape permutation. Each input
bit costs one forward tick and two backward ticks. -/
namespace ATL.Encoding.Listed.Forward.Gate
open Complexity
variable {n a : Nat} (M : Machine n a)
variable (q : Fin n) (w : Word)

theorem one (i : Nat) (h : i < w.length) :
    run M 2 (copy q w (i+1)) = copy q w i := by
  have e : ((i+1 : Nat) : Int)-1 = i := by omega
  simp only [copy,atHead,run,tick,e,Machine.initialTape_get w i h]
  rw [List.drop_eq_getElem_cons h]
  exact congrArg (fun s => System.mk .copy (atHead q w (i-1 : Int)) s)
    (push w[i] (w.drop (i+1)))

theorem backward (i : Nat) (h : i ≤ w.length) :
    run M (2*i) (copy q w i) = copy q w 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,add,one _ _ _ i h,ih (by omega)]

def active (s : Engine.System) : System n a := ⟨.engine,atHead q w (-1),s⟩

theorem handoff :
    run M (3*w.length+2) (seek q w 0) = active q w (loaded w) := by
  rw [show 3*w.length+2 = w.length+1+(2*w.length+1) by omega,
    add,turn,add,backward _ _ _ _ (by omega)]
  simp only [copy,atHead,run,tick,Int.natCast_zero,Int.zero_sub,
    Machine.initialTape_blank w (-1) (Or.inl (by decide)),List.drop_zero,active]

theorem engine (s : Engine.System) (t : Nat) :
    run M t (active q w s) = active q w (Engine.after t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => exact ih _

end ATL.Encoding.Listed.Forward.Gate
