import ATL.Complexity.DecisionLink

/-! Insert a hidden interval into an integer tape. The enlarged
alphabet distinguishes the interval from every simulated work symbol.
The hidden cells may carry arbitrary data independent of the simulation. -/
namespace ATL.Complexity.GapTape
open DecisionLink

variable {a h : Nat}

def visible (h : Nat) : Symbol a → Symbol (a+h)
  | .blank => .blank
  | .input b => .input b
  | .work i => .work ⟨i.val,by omega⟩

def hidden (a : Nat) (i : Fin h) : Symbol (a+h) := .work (right a i)

def decode (a h : Nat) : Symbol (a+h) → Option (Symbol a)
  | .blank => some .blank
  | .input b => some (.input b)
  | .work i => if lt : i.val < a then some (.work ⟨i.val,lt⟩) else none

theorem decode_visible (x : Symbol a) : decode a h (visible h x) = some x := by
  cases x <;> simp [visible,decode]

theorem decode_hidden (i : Fin h) : decode a h (hidden a i) = none := by
  simp [decode,hidden,right,show ¬ a+i.val < a by omega]

structure Gap (h : Nat) where
  cut : Int
  width : Nat
  data : Int → Fin h

variable (g : Gap h)

def addr (i : Int) := if i < g.cut then i else i+g.width

def expand (s : Tape a) : Tape (a+h) := fun j =>
  if j < g.cut then visible h (s j)
  else if j < g.cut+g.width then hidden a (g.data j)
  else visible h (s (j-g.width))

theorem at_addr (s : Tape a) (i : Int) :
    expand g s (addr g i) = visible h (s i) := by
  unfold addr expand
  split
  · rfl
  · rw [if_neg (by omega),if_neg (by omega),Int.add_sub_cancel]

theorem inside (s : Tape a) {j : Int} (lo : g.cut ≤ j) (hi : j < g.cut+g.width) :
    decode a h (expand g s j) = none := by
  rw [expand,if_neg (by omega),if_pos hi,decode_hidden]

theorem outside (s : Tape a) (i : Int) :
    decode a h (expand g s (addr g i)) = some (s i) := by
  rw [at_addr,decode_visible]

theorem update (s : Tape a) (i : Int) (x : Symbol a) :
    (fun j => if j = addr g i then visible h x else expand g s j) =
      expand g (fun z => if z = i then x else s z) := by
  funext j
  by_cases eq : j = addr g i
  · subst j; rw [if_pos rfl,at_addr,if_pos rfl]
  rw [if_neg eq]
  unfold addr at eq
  unfold expand
  split
  · dsimp only; rw [if_neg (by split at eq <;> omega)]
  · split
    · rfl
    · dsimp only; rw [if_neg (by split at eq <;> omega)]

end ATL.Complexity.GapTape
