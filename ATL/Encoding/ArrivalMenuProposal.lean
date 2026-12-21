import ATL.Encoding.ArrivalMenuFlush

/-! A complete proposal, charged through the return to dispatch. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open State Tags

def cost (xs : List Item) (a i : Nat) :=
  1 + Head.time a i xs + 1 + drain (select a i xs).1

theorem dispatch (xs : List Item) (a i w n : Nat) (s o : Word)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    let c := Tape.stream xs
    run (cost xs a i) (ask ⟨s,n+1,c,w,a,i⟩ o) =
      ask ⟨s,n,c,w,a,i+1⟩ (push (proposed (select a i xs)) o) := by
  let c := Tape.stream xs
  have h := embed s o n (Head.time a i xs) (Head.init a i w c Head.empty)
    (fun t ht e => Nat.not_le_of_lt ht ((Head.first xs a i w _ ok t).mp e))
  unfold c at h
  rw [Head.pass _ _ _ _ _ ok] at h
  dsimp only
  rw [cost,add,add _ 1,add 1 (Head.time a i xs)]
  have one (v : State) : run 1 v = step v := rfl
  rw [one,one,step,h,step]
  exact flush ⟨s,n,c,w,a,i⟩ _ o

theorem selected (xs : List Item) (a i : Nat) :
    let ts := (select a i xs).1
    ts.length + 2*ts.flatten.length ≤ Tape.passed xs := by
  induction xs with
  | nil => simp [select,Tape.passed]
  | cons x xs ih =>
    obtain ⟨p,t⟩ := x
    cases e : (ActionBits.inspect i a p).1 <;>
      simp only [select,e,Bool.false_eq_true,if_false,if_true,List.length_cons,
        List.flatten_cons,List.length_append,Tape.passed,List.map_cons,List.sum_cons] at ih ⊢
      <;> omega

theorem cost_bound (xs : List Item) (a i : Nat) (ne : xs ≠ []) :
    cost xs a i ≤ 13*Tape.passed xs := by
  have h := Head.budget a i xs
  have p := Head.nonempty_cost xs ne
  have e := selected xs a i
  dsimp only [cost,drain]
  omega

end ATL.Encoding.Listed.Forward.MenuControl
