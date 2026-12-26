import ATL.Encoding.GuardedSetBuild

namespace ATL.Encoding.Guarded.FromATS.Canonical.Checks
open Listed.Sets

/- A prefix and an extension can be marked independently, even
though the concrete menu algorithm only uses a single key length. -/
private def tree := (Trie.put [true,false] .empty).out.2
private def both := (Trie.put [true] tree).out.2

#guard !(Trie.has [true] tree)
#guard Trie.has [true] both
#guard Trie.has [true,false] both
#guard !(Trie.has [true,true] both)
#guard (Trie.put [true,false] both).out.1
#guard (Trie.put [true,false] both).cost == 22

/- Support sorting, detection of extensional duplicates and the
last-occurrence convention all matter in this menu. -/
private def raw : List (List (Fin 3)) := [[2,0,2],[1],[0,2],[2,2],[1,1]]
#guard (inspect raw.head!).out == ([true,false,true],[0,2])
#guard (menu raw).out.2 == [[0,2],[2],[1]]
#guard (menu raw).cost == 447
#guard (menu ([[],[]] : List (List (Fin 0)))).out.2 == [[]]
#guard (menu ([[],[]] : List (List (Fin 0)))).cost == 30
#guard (menu ([[],[0],[]] : List (List (Fin 1)))).out.2 == [[0],[]]

private def tri : Listed.Source where
  players := ⟨2,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨3,by decide⟩
  start := 0
  rows _ := {
    labels := #v[true]
    moves := fun a => if a.val = 0 then [[0,0],[1],[2],[0]] else [[0,1,2,2]]
    positive := by intro a; split <;> decide }
  formula := .atom 0

private theorem valid : tri.Valid := tri.valid_iff.mp (by decide)

example : (tri.system valid).toModel.AlternatingBisimulation (result tri).toModel Eq :=
  correct tri valid

#guard (generate tri).out.length == 3
#guard (generate tri).out.all (fun e => e.counts.map Subtype.val == [3,1])
#guard (generate tri).out.map (fun e => e.program.fallback.val) == [0,1,2]
#guard let r := read tri tri.start
       (fullProfiles r.menus).map (fun j => (r.program.run j).val) == [1,2,0]
#guard storage tri == 135
#guard overhead tri == 1392
#guard (generate tri).cost == 2144
#guard (generate (Repetition.exampleGame 0 0)).cost == 106
#guard (generate (Repetition.exampleGame 0 5)).cost == 121
#guard (generate (Repetition.exampleGame 5 0)).cost == 286
#guard storage (Repetition.exampleGame 5 7) == 12


end ATL.Encoding.Guarded.FromATS.Canonical.Checks
