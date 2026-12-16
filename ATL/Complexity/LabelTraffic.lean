import ATL.Complexity.LabelAnswer

/-! Count decoded key loads. Register i advances once per completed
state. Between a load and that increment the controller owes one credit. -/
namespace ATL.Complexity.LabelTraffic
open WordISA WordPath LabelCode
open BooleanCode (PC)

def fee : Ins PC → Nat
  | .load _ .key .. => 1
  | _ => 0

def credit : PC → Nat
  | .offset | .save | .inc => 1
  | _ => 0

def seen (z : State PC) := z.f.i+credit z.pc

def count (a : Args) : Nat → State PC → Nat
  | 0, _ => 0
  | n+1, z => fee (code z.pc) + count a n (tick a code z)

def live : PC → Prop
  | .start | .dest | .init | .test | .label | .addr | .read | .offset | .save | .inc
  | .install | .height | .done => True
  | _ => False

def Good (z : State PC) := live z.pc ∧
  (z.pc = .start ∨ z.pc = .dest ∨ z.pc = .init → z.f.i = 0)

theorem step (a : Args) (z : State PC) (h : Good z) :
    Good (tick a code z) ∧ seen z + fee (code z.pc) = seen (tick a code z) := by
  obtain ⟨pc,f,m⟩ := z
  cases pc <;>
    simp [Good,live,code,BooleanCode.code,tick,seen,fee,File.set] at h ⊢
  all_goals first
    | (simp [credit,eval,val,File.get, *] <;> omega)
    | (by_cases e : val a f (.reg .i) < val a f .q <;> simp [e,credit])

theorem total (a : Args) (n : Nat) (z : State PC) (h : Good z) :
    seen z + count a n z = seen (iterate (tick a code) n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v,e⟩ := step a z h
    rw [count,iterate,← Nat.add_assoc,e,ih _ v]

theorem loads {q p a B : Nat} {s : RegionProgram.State} {b : IndexMemory.Bank}
    {f : Fin q → Bool} (h : Ready true q p a s b f B) :
    count (args q p a s) (7*q+6) (start s b) = q := by
  obtain ⟨z,r,_,_,atEnd⟩ := LabelReturn.detail h
  have t := total (args q p a s) (7*q+6) (start s b) (by simp [Good,start,BooleanReturn.start,live,zero])
  have eq := WordPath.result r
  change iterate (tick (args q p a s) code) (7*q+6) (start s b) = z at eq
  rw [eq] at t
  simpa [seen,start,BooleanReturn.start,zero,atEnd.1,atEnd.2,credit] using t

end ATL.Complexity.LabelTraffic
