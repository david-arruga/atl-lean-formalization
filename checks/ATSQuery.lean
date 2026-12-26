import ATL.Complexity.ATSQueryBound
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSQuery.Tests
open Encoding Encoding.Listed ATSClauses.CNF

private def satisfies {m : Nat} (f : Form m) (v : Fin m → Bool) : Bool :=
  f.all fun c => c.any fun l => v l.1 == l.2

private def firstPlayer (a : Fin 2) := a == 0
private def zero (t : Fin 2) := t == 0
private def r := Raw.row 1
private def only : r.Profile := fun _ => (0 : Fin 1)

#guard variables r == 6
#guard (write r firstPlayer zero).out.length == 6
#guard occurrences (write r firstPlayer zero).out == 10
#guard (write r firstPlayer zero).out == formula r firstPlayer zero
#guard satisfies (write r firstPlayer zero).out (label r firstPlayer only)
#guard !satisfies (write r firstPlayer (· == 1)).out (label r firstPlayer only)
#guard (write r firstPlayer zero).cost == 208
#guard satisfies (write r (fun _ => false) zero).out (label r (fun _ => false) only)
#guard !satisfies (write r firstPlayer zero).out (fun _ => true)
#guard !satisfies (write r firstPlayer zero).out (fun _ => false)

/-- Repeated positions and repeated incidences both cost work. -/
private def dup : Row 2 1 2 where
  labels := #v[true]
  moves a := if a = 0 then [[0,0],[1],[1]] else [[0,1]]
  positive a := by split <;> decide

private def choose : dup.Profile := fun a => ⟨0,dup.positive a⟩

example : dup.Valid := dup.run_ok.mp (by decide)
#guard variables dup == 8
#guard (pick dup 0 ⟨2,by decide⟩).val == 6
#guard (pick dup 1 ⟨0,by decide⟩).val == 7
#guard (write dup firstPlayer zero).out.length == 9
#guard occurrences (write dup firstPlayer zero).out == 18
#guard (write dup firstPlayer zero).out == formula dup firstPlayer zero
#guard (write dup firstPlayer zero).cost == 308
#guard satisfies (write dup firstPlayer zero).out (label dup firstPlayer choose)
#guard !satisfies (write dup (fun _ => false) zero).out (label dup (fun _ => false) choose)
#guard satisfies (write dup firstPlayer (fun _ => true)).out (fun i => decide (4 ≤ i.val))

example : Sat (formula r firstPlayer zero) := by
  apply (correct Raw.x Raw.valid Raw.x.start firstPlayer zero).mpr
  exact ⟨fun _ _ => (0 : Fin 1),fun j _ => beq_iff_eq.mpr (Raw.real 1 j)⟩

example : ¬ Sat (formula r firstPlayer (· == 1)) := by
  apply mt (correct Raw.x Raw.valid Raw.x.start firstPlayer (fun i : Fin 2 => i == 1)).mp
  rintro ⟨m,h⟩
  obtain ⟨j,e⟩ := (Raw.x.system Raw.valid).toModel.exists_completion _ _ m
  have v := beq_iff_eq.mp (h j e)
  have := (Raw.real 1 j).symm.trans v
  contradiction

end ATL.Complexity.ATSQuery.Tests
