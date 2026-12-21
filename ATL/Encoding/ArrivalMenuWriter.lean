import ATL.Encoding.ArrivalMenuDirectory

/-! Replace the menu portion of the prepared writer by local executions.
The rest of the writer is still a functional scheduler. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open Tags Wire.Pull.Header Slices

def assemble (y : Generate.Ready) : Option Word × Nat :=
  let u := Generate.capacity y
  let i : Fin u.val := ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  let r := drive u.val (build y.keys.val) y.batches []
  let before := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val (y.batches.map Generate.Prepared.row)
  (r.1.map (fun d => before ++ d.reverse ++ y.query),r.2)

theorem result (y : Input) :
    let z := Generate.ready y
    let r := assemble z
    r.1 = some (Generate.assemble z).1.1 ∧
    r.2 ≤ 34*(Generate.assemble z).2.2 + y.rows.length := by
  have fit : y.keys.val + volume y.rows ≤ (Generate.capacity (Generate.ready y)).val := by
    rw [Generate.capacity_eq]
    exact Nat.le_refl _
  have h := correct _ _ _ [] fit
  have eq := h.1
  have le := h.2
  simp only [assemble,Generate.assemble,Generate.emit,Generate.ready,Generate.directory_eq]
  unfold Generate.ready at eq le
  rw [eq]
  simp only [push,List.append_nil,List.reverse_reverse,Option.map_some,true_and]
  exact le

def report (w : Word) : Option Word × Nat :=
  match Generate.parse w with
  | none => (none,0)
  | some y => assemble y

theorem same (w : Word) : (report w).1 = Generate.write w := by
  rw [report,Generate.write,Generate.report,Generate.parse_eq]
  cases Slices.parse w with
  | none => rfl
  | some y => exact (result y).1

theorem limit_all (w : Word) :
    (report w).2 ≤ 204*w.length^3 + w.length := by
  have l := (Tape.bounds w).2
  have h : (report w).2 ≤ 34*(Generate.report w).1.2.2 + w.length := by
    rw [report,Generate.report,Generate.parse_eq,Slices.parse_eq]
    cases e : decodeGame w with
    | none => exact Nat.zero_le _
    | some x =>
      have f : (view x).rows.length ≤ w.length := by
        simpa [view,parts] using (GameBounds.decoded e).states
      exact Nat.le_trans (result (view x)).2 (Nat.add_le_add_left f _)
  rw [Generate.erase] at h
  omega

end ATL.Encoding.Listed.Forward.MenuControl
