import ATL.Encoding.ListedProjectBorrow

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Arithmetic

variable {q : Nat}

/-- Archive every consumed bit. Only selected fields also reach the output. -/
def save (s : Store) (c : Bool) (x : Word) : Store :=
  {s with archive := x.reverse ++ s.archive,
          out := if c then x.reverse ++ s.out else s.out}

theorem save_nil (s : Store) (c : Bool) : save s c [] = s := by simp [save]

theorem save_append (s : Store) (c : Bool) (x y : Word) :
    save (save s c x) c y = save s c (x++y) := by
  cases c <;> simp [save,List.append_assoc]

theorem header (s : Store) (n i : Nat) :
    Steps (.field,{s with src := putHeader n s.src,slots := marks i}) (n+1)
      (.slot false,{save s false (putHeader n []) with slots := marks (i+n)}) := by
  induction n generalizing s i with
  | zero =>
    rw [Nat.add_zero]
    exact .more rfl (.refl _)
  | succ n ih =>
    rw [show i+n.succ = i.succ+n by omega,show putHeader n.succ [] = [true] ++ putHeader n [] from rfl,
      ← save_append]
    exact .more rfl (ih (save s false [true]) (i+1))

theorem size (s : Store) (n i : Nat) (f c : Bool) :
    Steps (.size f c,{s with src := putHeader n s.src,items := marks i}) (n+1)
      (.item f c,{save s c (putHeader n []) with items := marks (i+n)}) := by
  induction n generalizing s i with
  | zero =>
    rw [Nat.add_zero]
    cases c <;> exact .more rfl (.refl _)
  | succ n ih =>
    rw [show i+n.succ = i.succ+n by omega,show putHeader n.succ [] = [true] ++ putHeader n [] from rfl,
      ← save_append]
    refine .more rfl ?_
    cases c
    · exact ih (save s false [true]) (i+1)
    · exact ih (save s true [true]) (i+1)

theorem reset (s : Store) (i j : Nat) (f c : Bool) :
    Steps (.reset f c,{s with width := marks i,used := marks j}) (j+1)
      (.item f c,{s with width := marks (i+j),used := []}) := by
  induction j generalizing i with
  | zero => rw [Nat.add_zero]; exact .more rfl (.refl _)
  | succ j ih =>
    rw [show i+j.succ = i.succ+j by omega,marks_succ]
    exact .more rfl (ih (i+1))

theorem bits (s : Store) (x : Word) (i : Nat) (f c : Bool) :
    Steps (.bit f c,{s with src := x ++ s.src,width := marks x.length,used := marks i})
      (x.length+1)
      (.reset f c,{save s c x with width := [],used := marks (i+x.length)}) := by
  induction x generalizing s i with
  | nil => rw [save_nil,Nat.add_zero]; exact .more rfl (.refl _)
  | cons b x ih =>
    rw [List.length_cons,show i+x.length.succ = i.succ+x.length by omega,
      show b :: x = [b] ++ x from rfl,← save_append]
    refine .more rfl ?_
    cases c
    · exact ih (save s false [b]) (i+1)
    · exact ih (save s true [b]) (i+1)

end ATL.Encoding.Listed.Wire.Pull.Project
