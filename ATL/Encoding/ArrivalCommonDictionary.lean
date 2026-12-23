import ATL.Encoding.ArrivalCommonSlots

/-! The dictionary loop is driven by the unary key counter. Flushing a
row puts it before the preceding output, exactly as in RowPass.runList.
This order is observable and will need a separate ordering pass to obtain
the forward wire format. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
variable {k p u : Nat}

def boundary (k p u count : Nat) (input output : Word) (q : PC := .rows) :=
  state q ⟨output,count,p,k,0,indexWidth u⟩ input ⟨[],[]⟩ 0 0

def rowTime (r : Row k p u) :=
  1 + searchTime r + slotTime r + ((compact r).length + 1)

theorem row (r : Row k p u) (n : Nat) (s o : Word) :
    run (rowTime r) (boundary k p u (n+1) (ordinary r ++ s) o) =
      boundary k p u n s (compact r ++ o) := by
  let d : Frame := ⟨o,n,p,k,0,indexWidth u⟩
  have f := flush d (compact r).reverse s
  rw [List.reverse_reverse,List.length_reverse] at f
  rw [rowTime,add,add (1+searchTime r),add 1,
    show run 1 (boundary k p u (n+1) (ordinary r ++ s) o) =
      state (.labels true) d (ordinary r ++ s) ⟨[],[]⟩ 0 0 by rfl,
    search r d s rfl rfl rfl rfl,writeRow r d s rfl rfl rfl rfl]
  exact f

def time (rs : List (Row k p u)) := (rs.map rowTime).sum

theorem dictionary (rs : List (Row k p u)) (s o : Word) :
    run (time rs) (boundary k p u rs.length (rs.flatMap ordinary ++ s) o) =
      boundary k p u 0 s (rs.reverse.flatMap compact ++ o) := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih =>
    rw [time,List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,
      List.append_assoc,add,row,← time,ih,List.reverse_cons,List.flatMap_append,
      List.flatMap_singleton,List.append_assoc]

theorem fixed {x : State} (h : x.pc = .done) (n : Nat) : run n x = x := by
  cases x with
  | mk q b =>
    change q = .done at h
    subst q
    induction n with
    | zero => rfl
    | succ n ih => exact ih

theorem first (rs : List (Row k p u)) (s o : Word) :
    let start := boundary k p u rs.length (rs.flatMap ordinary ++ s) o
    let finish := boundary k p u 0 s (rs.reverse.flatMap compact ++ o) .done
    run (time rs + 1) start = finish ∧
      ∀ n, (run n start).pc = .done ↔ time rs + 1 ≤ n := by
  intro start finish
  have pre := dictionary rs s o
  have g : run (time rs+1) start = finish := by
    rw [add]; unfold start; rw [pre]; rfl
  refine ⟨g,fun n => ⟨?_,?_⟩⟩
  · intro hn
    apply Classical.byContradiction
    intro late
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n ≤ time rs by omega)
    change run (time rs) start = _ at pre
    rw [e,add, fixed hn] at pre
    rw [pre] at hn
    contradiction
  · intro le
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le le
    rw [e,add,g,fixed (by rfl)]
    rfl

end ATL.Encoding.Listed.Forward.Common.Scanner
