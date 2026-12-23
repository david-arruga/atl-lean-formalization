import ATL.Encoding.ArrivalCommonVisit

/-! A clock in static row statistics. No simulated transition counts
are needed for the dictionary. Row reversal in the full writer adds
another copy of each compact row. -/
namespace ATL.Encoding.Listed.Forward.Common
namespace Scanner
variable {k p u : Nat} (r : Row k p u)

def extra :=
  3*prefixBits r + 2*volume r (inspected r) + 2*(inspected r).length +
    miss r (List.finRange k) + 2*r.weight + 2*k

theorem row_exact :
    rowTime r = 2*(ordinary r).length + (compact r).length + extra r + 10 := by
  rw [rowTime,search_exact,slots_full,extra]
  omega

theorem projected (hp : 0 < p) (s o : Word) :
    let i := (RowPass.inputField k p u hp).bits r
    let y := (RowPass.outputField k p u hp).bits (pack r)
    let t := 4*i.length + 2*y.length + 2*extra r + 22
    First (boot k p u 1 (i ++ s) o) t (result k p u s (y ++ o)) ∧
      RowPass.run k p u hp (i ++ s) o = some (s,y ++ o) := by
  have g := one r hp s o
  rw [row_exact,ordinary_eq r hp,compact_eq r hp] at g
  dsimp only at g ⊢
  have e (a b c : Nat) : 2*(2*a+b+c+10+1) = 4*a+2*b+2*c+22 := by omega
  rwa [e] at g

end Scanner

namespace Writer
variable {k p u : Nat}

def excess (rs : List (Row k p u)) := (rs.map Scanner.extra).sum

theorem many_exact (rs : List (Row k p u)) :
    many rs = 2*(rs.flatMap Scanner.ordinary).length +
      2*(rs.flatMap Scanner.compact).length + excess rs + 14*rs.length + 1 := by
  induction rs with
  | nil => simp [many,excess]
  | cons r rs ih =>
    rw [many,List.map_cons,List.sum_cons,Nat.add_assoc,← many,ih,perRow,Scanner.row_exact]
    simp only [excess,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.length_append,List.length_cons]
    omega

def ledger (d : Bare.Table) :=
  let rs := RowPass.tableRows d
  2*setup d.players.val d.atoms.val d.states.val d.keys.val +
    4*(rs.flatMap Scanner.ordinary).length + 4*(rs.flatMap Scanner.compact).length +
    2*excess rs + 28*d.keys.val + 2*(encode (compress d)).length + 4

theorem ledger_eq (d : Bare.Table) : ledger d = ticks d := by
  have h : (RowPass.tableRows d).length = d.keys.val := by simp [RowPass.tableRows]
  rw [ledger,ticks,cost,many_exact,h]
  omega

theorem ledger_halt (d : Bare.Table) (s : Word) :
    let x := Local.install (boot (Bare.encode d ++ s))
    let y := Local.after prog (ledger d) x
    y.tapes.hits = Physical.place (encode (compress d)) ∧
    y.tapes.right = Physical.place s ∧
    (∀ n, Local.stopped prog (Local.after prog n x).phase = true ↔ ledger d ≤ n) ∧
    read (encode (compress d)) = some (compress d,[]) := by
  rw [ledger_eq]
  exact transfer d s

end Writer
end ATL.Encoding.Listed.Forward.Common
