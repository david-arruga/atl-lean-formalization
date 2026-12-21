import ATL.Encoding.ArrivalMenuProposal

/-! The menu size controls both the number of copies of the scan and
the action reset. No proposal index is supplied to the controller. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open State Tags

def work (xs : List Item) (a : Nat) : Nat → Nat → Nat
  | _,0 => 0
  | i,n+1 => cost xs a i + work xs a (i+1) n

def output (xs : List Item) (a i n : Nat) :=
  (List.finRange n).flatMap fun j => proposed (select a (i+j.val) xs)

theorem tail (xs : List Item) (a i n : Nat) :
    output xs a i (n+1) = proposed (select a i xs) ++ output xs a (i+1) n := by
  simp only [output,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
    Fin.val_zero,Nat.add_zero,Fin.val_succ]
  simp only [Nat.succ_add,Nat.add_succ]

theorem many (xs : List Item) (a i w n : Nat) (s o : Word)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    let c := Tape.stream xs
    run (work xs a i n) (ask ⟨s,n,c,w,a,i⟩ o) =
      ask ⟨s,0,c,w,a,i+n⟩ (push (output xs a i n) o) := by
  induction n generalizing i o with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [work,add,dispatch _ _ _ _ _ _ _ ok,ih,tail,push_append,Nat.succ_add]
    rfl

theorem bound (xs : List Item) (a i n : Nat) (ne : xs ≠ []) :
    work xs a i n ≤ n*(13*Tape.passed xs) := by
  induction n generalizing i with
  | zero => simp [work]
  | succ n ih =>
    rw [work,Nat.succ_mul,Nat.add_comm (n*_)]
    exact Nat.add_le_add (cost_bound _ _ _ ne) (ih _)

theorem load (s c o : Word) (w a n k : Nat) :
    run (n+1) (readMenu (putHeader n s) c w a k o) =
      ask ⟨s,k+n,c,w,a,0⟩ (push (putHeader n []) o) := by
  induction n generalizing o k with
  | zero => rfl
  | succ n ih =>
    rw [putHeader,run,step,ih,putHeader]
    simp [push,List.append_assoc,Nat.succ_add]
    rfl

theorem clear (s c o : Word) (w a n : Nat) :
    run (n+1) (ask ⟨s,0,c,w,a,n⟩ o) = readMenu s c w (a+1) 0 o := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def group (xs : List Item) (a n : Nat) := putHeader n [] ++ output xs a 0 n

def groupTime (xs : List Item) (a n : Nat) := n+1 + (work xs a 0 n + (n+1))

theorem player (xs : List Item) (a w n : Nat) (s o : Word)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    let c := Tape.stream xs
    run (groupTime xs a n) (readMenu (putHeader n s) c w a 0 o) =
      readMenu s c w (a+1) 0 (push (group xs a n) o) := by
  dsimp only
  rw [groupTime,add,load,Nat.zero_add,add,many _ _ _ _ _ _ _ ok,Nat.zero_add,clear,
    group,push_append]

end ATL.Encoding.Listed.Forward.MenuControl
