import ATL.Complexity.CounterSearch
import ATL.Complexity.IndexedAtom

/-! Only truth bits enter the physical stack. The original reports
count a different search, so their cost fields are never copied. -/
namespace ATL.Complexity.CounterRegions
open Encoding RegionPass IndexedAtom

variable (x : GameInput) (w : Word)
local notation "Q" => x.states.val
local notation "Bits" => Vector Bool Q
local notation "Mask" => Vector Bool x.players.val

def pass (c : Mask) (v : Bits) (gate : Fin Q → Bool → Bool) : Bits :=
  Vector.ofFn fun s => gate s (CounterSearch.test x w s c ⟨v,0,0⟩).1

def safe (c : Mask) (v : Bits) : Nat → Bits
  | 0 => Vector.replicate Q true
  | i+1 => pass x w c (safe c v i) fun s z => v[s.val] && z

def untilBits (c : Mask) (v t : Bits) : Nat → Bits
  | 0 => t
  | i+1 => pass x w c (untilBits c v t i) fun s z => t[s.val] || (v[s.val] && z)

variable {w} (h : decodeGame w = some x) (c : Vector Bool x.players.val) (r t : Report x.states.val)
include h

theorem exactPass (gate : Fin Q → Bool → Bool) :
    pass x w c r.bits gate = (sweep x c r gate).bits := by
  apply Vector.ext
  intro i hi
  simp only [pass,Vector.getElem_ofFn,CounterSearch.correct x h,atS,RegionPass.next,sweep]
  rfl

theorem exactNext :
    pass x w c r.bits (fun _ z => z) = (RegionPass.next x c r).bits :=
  exactPass x h c r _

theorem exactSafe (i : Nat) : safe x w c r.bits i = (safety x c r i).bits := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [safe,ih,safety]
    exact exactPass x h c _ _

theorem exactUntil (i : Nat) :
    untilBits x w c r.bits t.bits i = (reach x c r t i).bits := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [untilBits,ih,reach]
    exact exactPass x h c _ _

omit h in
theorem stack (v : Bits) (st : List (Report Q)) (eq : v = r.bits) :
    layoutAt x (⟨v,0,0⟩ :: st) = layoutAt x (r :: st) := by
  rw [eq]
  rfl

end ATL.Complexity.CounterRegions
