import ATL.Complexity.Machine

/-! A deterministic transducer reads a marked input and one work cell.
An instruction appends at most one bit to a write-only output stream. -/
namespace ATL.Complexity

inductive InputSymbol where
  | left
  | bit (b : Bool)
  | right
  deriving DecidableEq

structure Command (n a : Nat) where
  target : Fin n
  inputMove : Motion
  write : Symbol a
  workMove : Motion
  emit : Option Bool

structure Transducer (n a : Nat) where
  start : Fin n
  halt : Fin n → Bool
  transition : Fin n → InputSymbol → Symbol a → Command n a

namespace Transducer

abbrev Position (w : List Bool) := Fin (w.length + 2)

def read (w : List Bool) (i : Position w) : InputSymbol :=
  if i.val = 0 then .left else
    match w[i.val - 1]? with
    | none => .right
    | some b => .bit b

@[simp] theorem read_left (w : List Bool) : read w 0 = .left := by simp [read]

theorem read_bit (w : List Bool) (j : Nat) (h : j < w.length) :
    read w ⟨j+1,by omega⟩ = .bit w[j] := by
  simp [read,List.getElem?_eq_getElem h]

theorem read_right (w : List Bool) :
    read w ⟨w.length+1,by omega⟩ = .right := by simp [read]

/-- Outward moves at either endmarker stay on the marker. -/
def shift {w : List Bool} (i : Position w) : Motion → Position w
  | .left => ⟨i.val-1,by omega⟩
  | .stay => i
  | .right => ⟨min (i.val+1) (w.length+1),by omega⟩

def move (j : Nat) : Motion → Nat
  | .left => j-1
  | .stay => j
  | .right => j+1

/-- Only internal data can affect future transitions. The work tape is
one-sided, with a clamped left move at position zero. -/
structure Internal (n a : Nat) (w : List Bool) where
  control : Fin n
  input : Position w
  head : Nat
  tape : Nat → Symbol a

variable {n a : Nat} (M : Transducer n a) {w : List Bool}

def initial (w : List Bool) : Internal n a w :=
  ⟨M.start,0,0,fun _ => .blank⟩

def tick (c : Internal n a w) : Internal n a w × Option Bool :=
  if M.halt c.control then (c,none) else
    let cmd := M.transition c.control (read w c.input) (c.tape c.head)
    (⟨cmd.target,shift c.input cmd.inputMove,move c.head cmd.workMove,
      fun i => if i = c.head then cmd.write else c.tape i⟩,cmd.emit)

def run (w : List Bool) : Nat → Internal n a w
  | 0 => M.initial w
  | t+1 => (M.tick (run w t)).1

def output (w : List Bool) : Nat → List Bool
  | 0 => []
  | t+1 => output w t ++ (M.tick (M.run w t)).2.toList

def Halted (w : List Bool) (t : Nat) : Prop := M.halt (M.run w t).control = true

def FirstHalt (w : List Bool) (t : Nat) : Prop :=
  M.Halted w t ∧ ∀ s < t, ¬ M.Halted w s

theorem frozen {t u : Nat} (h : M.Halted w t) (le : t ≤ u) :
    M.run w u = M.run w t ∧ M.output w u = M.output w t := by
  induction le with
  | refl => exact ⟨rfl,rfl⟩
  | step _ ih =>
    unfold Halted at h
    rw [run,output,ih.1,ih.2]
    simp [tick,h]

theorem firstHalt_unique {s t : Nat} (hs : M.FirstHalt w s) (ht : M.FirstHalt w t) :
    s = t :=
  Nat.le_antisymm (Nat.le_of_not_gt fun lt => hs.2 _ lt ht.1)
    (Nat.le_of_not_gt fun lt => ht.2 _ lt hs.1)

theorem output_length (w : List Bool) (t : Nat) : (M.output w t).length ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [output,List.length_append]
    cases (M.tick (M.run w t)).2 <;> simp <;> omega

/-- A repeated internal configuration reproduces the same suffix, even
when the output prefixes have different lengths. -/
theorem continuation {s t : Nat} (e : M.run w s = M.run w t) (k : Nat) :
    M.run w (s+k) = M.run w (t+k) ∧
    ∃ bits, M.output w (s+k) = M.output w s ++ bits ∧
      M.output w (t+k) = M.output w t ++ bits := by
  induction k with
  | zero => exact ⟨e,[],by simp,by simp⟩
  | succ k ih =>
    obtain ⟨eq,bits,left,right⟩ := ih
    rw [Nat.add_succ,Nat.add_succ,run,run,output,output,left,right,eq]
    exact ⟨rfl,_,List.append_assoc ..,List.append_assoc ..⟩

theorem no_repeat {u : Nat} (h : M.FirstHalt w u) {s t : Nat}
    (lt : s < t) (le : t ≤ u) : M.run w s ≠ M.run w t := by
  intro e
  have same := (M.continuation e (u-t)).1
  rw [Nat.add_sub_of_le le] at same
  apply h.2 (s+(u-t)) (by omega)
  unfold Halted
  rw [same]
  exact h.1

end Transducer
end ATL.Complexity
