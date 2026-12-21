import ATL.Encoding.ArrivalMenuClock

/-! The scheduler prepares each framed cache once. Thread the reversed
output through the menu controls and charge their simulation budgets. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open Tags Wire.Pull.Header Slices Generate
variable {k p : Nat}

def drive (u : Nat) : Counter → List (Prepared k p) → Word → Option Word × Nat
  | _,[],o => (some o,0)
  | c,y::ys,o =>
    let m := mark u c y.layer.words
    let t := Tape.stream m.1
    let s := input y.row.menus
    let n := fuel s t
    match execute n (.readMenu s t (indexWidth u) 0 0 (push y.row.labels.toList o)) with
    | .done _ _ _ z =>
      let r := drive u m.2 ys z
      (r.1,n+r.2)
    | _ => (none,n)

theorem correct (u b : Nat) (rs : List (Part k p)) (o : Word) (h : b+volume rs ≤ u) :
    let t := drive u (build b) (rs.map prepare) o
    let d := Tape.directory u (build b) rs
    t.1 = some (push d.block.out.bits o) ∧ t.2 ≤ 34*d.visits + rs.length := by
  induction rs generalizing b o with
  | nil => simp [drive,Tape.directory,push]
  | cons r rs ih =>
    have v : volume (r::rs) = entries r.menus + volume rs := rfl
    rw [v] at h
    have fit : b+entries r.menus ≤ u := by omega
    obtain ⟨le,hi⟩ := clocks u b r fit
    have e := bounded u b r o fit _ le
    unfold initial items at e
    have next : (mark u (build b) (ActionBits.store r.menus)).2 =
        build (b+entries r.menus) := by rw [final_counter,Tags.count]
    have tail := ih (b+entries r.menus)
      (push (Tape.render u (build b) r).block.out.bits o) (by omega)
    simp only [List.map_cons,drive,prepare,words,agrees,e,next,Tape.directory,
      Tape.next,join,push_append,List.length_cons]
    unfold items at hi
    exact ⟨tail.1,by have := tail.2; omega⟩

end ATL.Encoding.Listed.Forward.MenuControl
