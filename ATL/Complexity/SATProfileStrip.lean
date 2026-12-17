import ATL.Complexity.SATUniformCommon

/-! A player owns a field of w unary bits, with radix w+1.
Player zero is the least significant digit. A final separator
also represents the unique profile of a zero-player arena. -/
namespace ATL.Complexity.SATProfileStrip
open TapeView SATVoteDigits

abbrev Strip := Cells 1
def sep : Symbol 1 := .work 0
def bits (b : Bool) (n : Nat) : Strip := List.replicate n (.input b)
def field (w d : Nat) := bits true d ++ bits false (w-d)
def body (w : Nat) : List Nat → Strip
  | [] => [sep]
  | d :: ds => sep :: (field w d ++ body w ds)
def frame (l r : Strip) (w : Nat) (ds : List Nat) :=
  tape (l.reverse ++ .blank :: (body w ds ++ .blank :: r))

def code (w n i : Nat) := digits (w+1) n i

theorem length (w n i : Nat) : (code w n i).length = n := by
  unfold code
  induction n generalizing i <;> simp_all [digits]

theorem fits (w n i : Nat) : ∀ d ∈ code w n i, d ≤ w := by
  induction n generalizing i with
  | zero => simp [code,digits]
  | succ n ih =>
    rw [code,digits,List.forall_mem_cons]
    exact ⟨Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)),ih _⟩

theorem size (w : Nat) (ds : List Nat) (h : ∀ d ∈ ds, d ≤ w) :
    (body w ds).length = ds.length*(w+1)+1 := by
  induction ds with
  | nil => simp [body]
  | cons d ds ih =>
    rw [List.forall_mem_cons] at h
    simp only [body,List.length_cons,List.length_append,ih h.2,field,bits,List.length_replicate,
      Nat.succ_mul]
    omega

theorem width (w n i : Nat) : (body w (code w n i)).length = n*(w+1)+1 := by
  rw [size _ _ (fits w n i),length]

theorem zero (w n : Nat) : code w n 0 = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold code at *
    simp [digits,List.replicate_succ,ih]

theorem profile (w n : Nat) (i : Fin ((w+1)^n)) :
    code w n i.val = values (MoveTable.profileOfIndex (Nat.succ_pos w) i) :=
  decode _ i

end ATL.Complexity.SATProfileStrip
