import ATL.Complexity.WalkCode

/-! Count transfers by decoding the executed instructions. Partial
credits account for interruption between stores and the cursor advance. -/
namespace ATL.Complexity.WalkTraffic
open WordPath WordISA WalkCode

def writes : Ins PC → Nat
  | .save .key .. | .save .value .. => 1
  | _ => 0

def reads : Ins PC → Nat
  | .load _ .item .. => 1
  | _ => 0

def progress : PC → Nat
  | .proposal => 1
  | .second => 2
  | .target | .last => 3
  | .advance => 4
  | _ => 0

def fetched : PC → Nat
  | .last | .advance => 1
  | _ => 0

def stored (z : State PC) := 4*z.f.h + progress z.pc
def loaded (keep : Bool) (z : State PC) := (z.f.h + fetched z.pc)*keep.toNat

variable (a : Args) (keep : Bool)
local notation "T" => WordISA.tick a (code keep)

theorem one (z : State PC) :
    stored z + writes (code keep z.pc) = stored (T z) ∧
    loaded keep z + reads (code keep z.pc) = loaded keep (T z) := by
  obtain ⟨pc,f,m⟩ := z
  cases pc <;> cases keep <;>
    simp [stored,loaded,WordISA.tick,code,writes,reads,File.set] <;>
    first
    | (simp [progress,fetched,eval,val,File.get] <;> omega)
    | (split <;> simp [progress,fetched])

def count (fee : Ins PC → Nat) : Nat → State PC → Nat
  | 0, _ => 0
  | n+1, z => fee (code keep z.pc) + count fee n (T z)

theorem totals (n : Nat) (z : State PC) :
    stored z + count a keep writes n z = stored (iterate (T) n z) ∧
    loaded keep z + count a keep reads n z = loaded keep (iterate (T) n z) := by
  induction n generalizing z with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [count,iterate,← Nat.add_assoc,(one a keep z).1,(one a keep z).2]
    exact ih _

end ATL.Complexity.WalkTraffic
