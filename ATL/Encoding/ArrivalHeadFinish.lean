import ATL.Encoding.ArrivalHeadPass

/-! No lookahead fuel oracle is required. The first done state occurs
one transition after the cache head has returned to the origin. -/
namespace ATL.Encoding.Listed.Forward.Head
open State Tags

theorem before (l r : Word) (q : Query) (w : Nat) (o : Sink) :
    run l.length (rewind l r q w o) = rewind [] (l.reverse ++ r) q w o := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,run,step,ih,List.reverse_cons,List.append_assoc]
    rfl

theorem penultimate (xs : List Item) (a i w : Nat) (o : Sink)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    run (time a i xs - 1) (init a i w (Tape.stream xs) o) =
      rewind [] (Tape.stream xs) (start a i) w (collect (select a i xs).1 o) := by
  have h := traversal xs [] [] a i w o ok
  simp only [List.append_nil] at h
  rw [time,init,show ∀ n : Nat, n+2-1 = n+1 from fun _ => rfl,Nat.add_assoc,
      add,h,run,step,← List.length_reverse (as := Tape.stream xs),before,
      List.reverse_reverse,List.append_nil]

def finished : State → Bool
  | done .. => true
  | _ => false

theorem first (xs : List Item) (a i w : Nat) (o : Sink)
    (ok : ∀ x ∈ xs, x.2.length = w) (n : Nat) :
    finished (run n (init a i w (Tape.stream xs) o)) = true ↔ time a i xs ≤ n := by
  let s := init a i w (Tape.stream xs) o
  constructor
  · intro h
    apply Classical.byContradiction
    intro late
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show n ≤ time a i xs - 1 by omega)
    have p := penultimate xs a i w o ok
    rw [e,add] at p
    change finished (run n s) = true at h
    change run k (run n s) = _ at p
    cases e0 : run n s <;> rw [e0] at h p <;> simp [finished,stable] at h p
  · intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add,pass _ _ _ _ _ ok,stable]
    rfl

end ATL.Encoding.Listed.Forward.Head
