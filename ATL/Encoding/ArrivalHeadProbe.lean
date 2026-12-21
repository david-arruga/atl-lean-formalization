import ATL.Encoding.ArrivalHeadFinish

/-! Connect the local control to the previous executable reader. -/
namespace ATL.Encoding.Listed.Forward.Head
open Tags Wire.Pull.Header

theorem nonempty_cost (xs : List Item) (ne : xs ≠ []) : 0 < Tape.passed xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [Tape.passed,List.map_cons,List.sum_cons]
    omega

theorem constant (xs : List Item) (a i : Nat) (ne : xs ≠ []) :
    time a i xs ≤ 7*Tape.passed xs := by
  have := nonempty_cost xs ne
  have := budget a i xs
  omega

theorem actual (u b : Nat) (d : Menus k) (h : b+entries d ≤ u) (a i : Nat) :
    let ws := ActionBits.store d
    let xs := (mark u (build b) ws).1
    let t := Tape.stream xs
    let p := Tape.probe (indexWidth u) ws.length a i t
    let s := init a i (indexWidth u) t empty
    run (time a i xs) s =
      State.done t (start a i) (indexWidth u) (collect p.1.1 empty) ∧
    time a i xs ≤ 7*p.2 ∧
    ∀ n, finished (run n s) = true ↔ time a i xs ≤ n := by
  have fit : b+(ActionBits.store d).length ≤ u := by rw [Tags.count]; exact h
  have ok := Tape.widths u b _ fit
  have ne : (mark u (build b) (ActionBits.store d)).1 ≠ [] := by
    intro e
    have l := (Tape.metrics u b _ fit).1
    rw [e,List.length_nil,Tags.count] at l
    have := entries_pos d
    omega
  dsimp only
  rw [Tape.probe_eq _ _ _ fit]
  exact ⟨pass _ _ _ _ _ ok,constant _ _ _ ne,first _ _ _ _ _ ok⟩

end ATL.Encoding.Listed.Forward.Head
