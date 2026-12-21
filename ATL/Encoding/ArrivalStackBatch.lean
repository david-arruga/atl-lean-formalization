import ATL.Encoding.ArrivalStackTicks

/-! A sequence of first-halting calls with the same rule and an
output passed from row to row. Setup by the caller is explicit. -/
namespace ATL.Encoding.Listed.Forward.Physical
open Stack Wire.Pull.Header Slices Generate Tags
variable {k p : Nat}

def One (u : Nat) (c : Counter) (y : Prepared k p) (o z : Word) (t : Nat) : Prop :=
  let cache := Tape.stream (mark u c y.layer.words).1
  let m := install (boot (MenuControl.input y.row.menus) cache (indexWidth u)
    (MenuControl.push y.row.labels.toList o))
  after t m = install (terminal cache (indexWidth u) k z) ∧
  ∀ n, halted (after n m).phase = true ↔ t ≤ n

inductive Batch (u : Nat) : Counter → List (Prepared k p) → Word → Word → Nat → Prop
  | nil (c o) : Batch u c [] o o 0
  | cons {c r rs o y z t n} : One u c r o y t →
      Batch u (mark u c r.layer.words).2 rs y z n →
      Batch u c (r::rs) o z (t+n)

theorem one (u b : Nat) (r : Part k p) (o : Word) (h : b+entries r.menus ≤ u) :
    One u (build b) (prepare r) o
      (MenuControl.push (Tape.render u (build b) r).block.out.bits o)
      (2*MenuControl.duration u b r) := by
  simp only [One,prepare,words]
  exact row u b r o h

theorem batch (u b : Nat) (rs : List (Part k p)) (o : Word) (h : b+volume rs ≤ u) :
    Batch u (build b) (rs.map prepare) o
      (MenuControl.push (Tape.directory u (build b) rs).block.out.bits o)
      (2*MenuControl.elapsed u b rs) := by
  induction rs generalizing b o with
  | nil => simp [Tape.directory,MenuControl.push,MenuControl.elapsed]; exact .nil _ _
  | cons r rs ih =>
    change b + (entries r.menus + volume rs) ≤ u at h
    rw [List.map_cons,Tape.directory,MenuControl.elapsed,Nat.mul_add]
    simp only [Tape.next,join,MenuControl.push_append]
    apply Batch.cons (one u b r o (by omega))
    simp only [prepare,final_counter,Generate.length]
    exact ih _ _ (by omega)

theorem execution (w : Word) (y : Generate.Ready) (h : Generate.parse w = some y) :
    ∃ z, drive (Generate.capacity y).val (build y.keys.val) y.batches [] = some z ∧
      Batch (Generate.capacity y).val (build y.keys.val) y.batches [] z (2*MenuControl.ticks w) := by
  rw [Generate.parse_eq,Option.map_eq_some_iff] at h
  obtain ⟨x,e,rfl⟩ := h
  have fit : x.keys.val + volume x.rows ≤ (Slices.capacity x).val := Nat.le_refl _
  rw [Generate.capacity_eq,MenuControl.ticks,e,drive_eq]
  exact ⟨_,(MenuControl.correct _ _ _ [] fit).1,batch _ _ _ [] fit⟩

end ATL.Encoding.Listed.Forward.Physical
