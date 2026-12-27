import ATL.Complexity.SparseFields

/-! Read a prefix tree from right to left. At each stage the stack
is a forest whose records are exactly the suffix already consumed. -/
namespace ATL.Complexity.Sparse.Reader
open Encoding SingleArena Block.Paper
variable {k : Nat}
abbrev Tree (k : Nat) := Expr (Fin k) Nat

def step : Word → List (Tree k) → Option (List (Tree k))
  | true::v, fs => some (.atom (number v)::fs)
  | [false], fs => some (.bot::fs)
  | [false,false,true,false], f::g::fs => some (.imp f g::fs)
  | false::false::true::true::v, f::fs => (group k v).map fun C => .next C f::fs
  | false::true::false::false::v, f::fs => (group k v).map fun C => .always C f::fs
  | false::true::false::true::v, f::g::fs => (group k v).map fun C => .until C f g::fs
  | _, _ => none

def stack : List Word → Option (List (Tree k))
  | [] => some []
  | v::xs => (stack xs).bind (step v)

noncomputable def forest (fs : List (Tree k)) := fs.flatMap (fun f => tokens (rename bits f))

theorem step_sound (v : Word) (fs gs : List (Tree k)) (h : step v fs = some gs) :
    forest gs = v::forest fs := by
  unfold step at h
  split at h
  · cases h; simp [forest,rename,tokens,bits_number]
  · cases h; simp [forest,rename,tokens]
  · cases h; simp [forest,rename,tokens,LiteralMachine.arrow]
  · obtain ⟨C,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [group_sound e]
    simp [forest,rename,tokens,BlockWriter.x]
  · obtain ⟨C,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [group_sound e]
    simp [forest,rename,tokens,BlockWriter.g]
  · obtain ⟨C,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [group_sound e]
    simp [forest,rename,tokens,BlockWriter.u]
  · contradiction

theorem stack_sound (xs : List Word) (fs : List (Tree k)) (h : stack xs = some fs) :
    forest fs = xs := by
  induction xs generalizing fs with
  | nil => rw [stack] at h; cases h; rfl
  | cons v xs ih =>
    rw [stack,Option.bind_eq_some_iff] at h
    obtain ⟨gs,e,a⟩ := h
    rw [step_sound _ _ _ a,ih _ e]

theorem stack_ok (f : Tree k) (xs : List Word) (fs : List (Tree k))
    (h : stack xs = some fs) : stack (tokens (rename bits f) ++ xs) = some (f::fs) := by
  induction f generalizing xs fs with
  | atom a => simp [rename,tokens,stack,h,step,number_bits]
  | bot => simp [rename,tokens,stack,h,step]
  | imp f g ih jh | «until» _ f g ih jh =>
    simp only [rename,tokens,List.cons_append,List.append_assoc,stack,ih _ _ (jh xs fs h)]
    simp [LiteralMachine.arrow,BlockWriter.u,step,group_ok]
  | next _ f ih | always _ f ih =>
    simp only [rename,tokens,List.cons_append,stack,ih xs fs h]
    simp [BlockWriter.x,BlockWriter.g,step,group_ok]

end ATL.Complexity.Sparse.Reader
