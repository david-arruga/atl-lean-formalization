import ATL.Encoding.ListedCertBinary
import ATL.Encoding.ListedRaw

namespace ATL.Encoding.Listed.Certificate.BinaryChecks

/- Each player selects one bit of the successor. -/
private def square : Row 2 1 4 where
  labels := #v[true]
  moves a := if a = 0 then [[0,1],[2,3]] else [[0,2],[1,3]]
  positive a := by split <;> decide

example : square.Valid := square.run_ok.mp (by decide)

private def first (a : Fin 2) := a == 0
private def upper (t : Fin 4) := decide (t.val ≥ 2)
private def win (c : Fin 2 → Bool) (u : Fin 4 → Bool) (z : Word) :=
  (check square c u z).out

#guard bits [1,0] == [true,false,false]
#guard (parse 2 [true,false,false]).out == some [1,0]
#guard (parse 2 [true,false]).out == none
#guard (parse 2 [true,false,true]).out == none
#guard (parse 2 [true,false,false,false]).out == none
#guard !win first upper [true,false]
#guard !win first upper [true,false,true]
#guard !win first upper [true,false,false,false]

/- A legal choice for the second player cannot restrict the responses
of that player when only the first belongs to the coalition. -/
#guard win first upper (bits [1,0])
#guard win first upper (bits [1,1])
#guard !win first upper (bits [0,1])
#guard !win first (· == 2) (bits [1,0])
#guard win (fun _ => true) (· == 2) (bits [1,0])
#guard !win (fun _ => true) (· == 2) (bits [1,1])
#guard win (fun _ => false) (fun _ => true) (bits [0,0])
#guard !win (fun _ => false) upper (bits [1,1])

/- The syntax is valid but position two is unavailable. Even the
coordinate of an opponent is checked. -/
#guard (parse 2 (bits [1,2])).out == some [1,2]
#guard !win first (fun _ => true) (bits [2,0])
#guard !win first (fun _ => true) (bits [1,2])

/- State one lies in the selected proposal but no completion reaches
it. The certificate for the singleton target therefore succeeds. -/
#guard (Raw.row 1).moves 0 == [[0,1]]
#guard !(possibleNext (Raw.row 1) first (fun _ => 0) 1).out
#guard (check (Raw.row 1) first (· == 0) [false,false]).out
#guard !(check (Raw.row 1) first (· == 1) [false,false]).out

example : Raw.P.toModel.cpre Raw.C Raw.U 1 ∧
    (∀ m, ¬∀ t, Raw.P.contains Raw.C 1 m t → Raw.U t) :=
  ⟨Raw.cpre 1,Raw.raw 1⟩

end ATL.Encoding.Listed.Certificate.BinaryChecks
