import ATL.Complexity.MenuLayout
import ATL.Encoding.RowScan

/-! Consume one index before each increment. Fuel bounds attempts
even if the advertised table would exceed the available input. -/
namespace ATL.Complexity.MenuStream
open Encoding Block Skip MenuSweep MenuOrdinal MenuLayout

variable {k q : Nat} {d : Menus k} {ds es : Digits} {w r : Word}

def scan (q : Nat) : Nat → Digits → Reader
  | 0, _ => fun _ => none
  | n+1, ds => fun w => do
    let r ← dropValue (index q) w
    match inc ds with
    | none => some r
    | some es => scan q n es r

theorem consumed (h : dropValue (index q) w = some r) :
    w.length = indexWidth q + r.length := by
  obtain ⟨i,rfl⟩ := (drop_exact _ ..).mp h
  simp [index,putIndex_length]

theorem more (h : Ready d ds) (e : inc ds = some es) :
    Ready d es ∧ entries d - value ds = (entries d - value es)+1 := by
  have a := advance ds
  rw [e] at a
  obtain ⟨x,y⟩ : reset es = reset ds ∧ value es = value ds+1 := a
  have z : Ready d es := x.trans h
  have := (bound z).2.1
  exact ⟨z,by omega⟩

theorem last (h : Ready d ds) (e : inc ds = none) :
    entries d - value ds = 1 ∧ result ds = fresh d := by
  have a := advance ds
  rw [e] at a
  have z : value ds+1 = total ds := a
  rw [(bound h).1] at z
  exact ⟨by omega,by rw [result,e]; exact h⟩

theorem scan_eq (q n : Nat) (h : Ready d ds) (fuel : w.length / indexWidth q < n) :
    scan q n ds w = many (dropValue (index q)) (entries d - value ds) w := by
  induction n generalizing ds w with
  | zero => exact False.elim (Nat.not_lt_zero _ fuel)
  | succ n ih =>
    rw [scan]
    cases e : inc ds with
    | none =>
      rw [(last h e).1,many,many]
      simp
    | some es =>
      obtain ⟨ok,len⟩ := more h e
      rw [len,many]
      dsimp only [bind]
      cases u : dropValue (index q) w with
      | none => rfl
      | some r =>
        apply ih ok
        rw [consumed u,Nat.add_comm,Nat.add_div_right _ (indexWidth_pos q)] at fuel
        omega

def read (q : Nat) (d : Menus k) (w : Word) := scan q (w.length+1) (fresh d) w

theorem exact_table (q : Nat) (d : Menus k) (w r : Word) :
    read q d w = some r ↔ ∃ f, w = (tableBlock q d).bits f ++ r := by
  have e := (reset_spec (fresh d)).2.2.1
  rw [(layout d).1] at e
  rw [read,scan_eq q _ (d := d) (layout d).1 (Nat.lt_succ_of_le (Nat.div_le_self ..)),
    e,Nat.sub_zero]
  exact table q d w r

theorem agrees (q : Nat) (d : Menus k) (w : Word) :
    read q d w = RowScan.successors q (entries d) w := by
  apply Option.ext
  intro r
  exact (exact_table ..).trans (RowScan.successors_iff ..).symm

end ATL.Complexity.MenuStream
