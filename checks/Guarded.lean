import ATL.Encoding.GuardedTranslation
import ATL.Encoding.GuardedKeyGame
import ATL.Encoding.GuardedChoicesGame
import ATL.Encoding.GuardedCollect
import ATL.Encoding.GuardedDisjunction
import ATL.Encoding.GuardedRewrite

/-! Ordered programs, translation costs and compression tests. -/

namespace ATL.Encoding.Guarded.FromExplicit.GuardedKeyChecks

private def d : Menus 2 := fun i => if i == 0 then ⟨2,by decide⟩ else ⟨3,by decide⟩
private def exampleRow : GameRow 2 1 3 where
  labels := #v[true]
  menus := d
  next j := ⟨(2*(j 0).val + (j 1).val) % 3,Nat.mod_lt _ (by decide)⟩

private def compiled := compile 2 (bindings exampleRow)

#guard compiled.out.rules.length == 6
#guard compiled.out.size == 38
#guard compiled.cost == 99
#guard (fullProfiles exampleRow.menus).all fun j => compiled.out.run j == exampleRow.next j
#guard (fullProfiles exampleRow.menus).all fun j =>
  (compile 0 (bindings exampleRow).reverse).out.run j == exampleRow.next j

private def low : Joint d := fun i => ⟨0,(d i).property⟩
private def high : Joint d := fun i => ⟨(d i).val - 1,by have := (d i).property; omega⟩

#guard !(key low).out.eval (values high)
#guard (compile (2 : Fin 3) [(low,0),(low,1)]).out.run low == 0
#guard (compile (2 : Fin 3) [(low,0),(low,1)]).out.run high == 2

private def noAgents : Menus 0 := Fin.elim0
private def unitKey : Joint noAgents := fun i => Fin.elim0 i

#guard (key unitKey).out.size == 1
#guard (compile (0 : Fin 2) [(unitKey,1)]).out.run unitKey == 1
#guard (compile (0 : Fin 2) ([] : List (Joint noAgents × Fin 2))).cost == 3

end ATL.Encoding.Guarded.FromExplicit.GuardedKeyChecks

namespace ATL.Encoding.Guarded.FromExplicit.GuardedKeyGameChecks

private def rows (i : Fin 2) : GameRow 2 1 2 where
  labels := #v[i == 0]
  menus := fun _ => ⟨i.val + 1,Nat.succ_pos _⟩
  next j := if (j 0).val == (j 1).val then i else 0

#guard (translate (supplied rows)).out.length == 2
#guard (translate (supplied rows)).cost == 104
#guard (result (supplied rows) 0).program.rules.length == 1
#guard (result (supplied rows) 1).program.rules.length == 4
#guard (List.finRange 2).all fun i =>
  (fullProfiles (rows i).menus).all fun j =>
    (result (supplied rows) i).program.run j == (rows i).next j
#guard (result (supplied (fun _ => dummy 5)) 0).program.size == 14

end ATL.Encoding.Guarded.FromExplicit.GuardedKeyGameChecks

namespace ATL.Encoding.Guarded.ToExplicit.CheckGuarded
private def d : Menus 1 := fun _ => ⟨2,by decide⟩
private def z : Joint d := fun _ => ⟨0,by simp [d]⟩
private def o : Joint d := fun _ => ⟨1,by simp [d]⟩
private def r : Program 1 4 := ⟨[(.atom 0 3, 3),(.atom 0 1, 0),(.top, 1)], 2⟩
private def s : Program 1 4 := ⟨[(.disj (.neg (.top)) (.conj (.atom 0 1) (.top)),2)], 3⟩
private def empty : Program 1 4 := ⟨[],1⟩
#guard (run r (fun _ => 1)).out == 0
#guard (run r (fun _ => 1)).cost == 14
#guard (run r (fun _ => 3)).out == 3
#guard (run r (fun _ => 3)).cost == 8
#guard (run r (fun _ => 0)).cost == 18
#guard (table r (fullProfiles d)).out == [1,0]
#guard (table r (fullProfiles d)).cost == 39
#guard (table r [o,z,o]).out == [0,1,0]
#guard (table s [o,z,o]).out == [2,3,2]
#guard (table empty [z,o]).out == [1,1]
#guard (table empty [z,o]).cost == 15
#guard (table s (d := d) []).cost == 1
#guard (table (⟨[],1⟩ : Program 0 2) (fullProfiles (k := 0) Fin.elim0)).out == [1]
end ATL.Encoding.Guarded.ToExplicit.CheckGuarded

namespace ATL.Encoding.Guarded.ExamplesATS
open FromATS

/-- Two independent binary choices select the two bits of a destination.
The duplicate occurrence of zero changes the scan cost only. -/
private def square : Listed.Row 2 1 4 where
  labels := #v[true]
  moves a := if a.val = 0 then [[0,0,1],[2,3]] else [[0,2],[1,3]]
  positive a := by split <;> decide

private def legal (x y : Fin 2) : square.Profile :=
  fun a => ⟨(if a.val = 0 then x else y).val,by
    change _ < (square.moves a).length
    simp only [square]
    split <;> simp⟩

private def run (x y : Fin 2) := (compile square 3).out.run (legal x y)

#guard (compile square 3).out.rules.map Prod.snd == [0,1,2,3]
#guard run 0 0 == 0
#guard run 0 1 == 1
#guard run 1 0 == 2
#guard run 1 1 == 3
#guard square.weight == 9
#guard (compile square 3).cost == 327
#guard (compile square 3).out.size == 50

/-- Invalid rows can have several matching guards. First match wins
even when the fallback and the order inside the proposal disagree. -/
private def tied : Listed.Row 1 0 2 where
  labels := #v[]
  moves _ := [[1,0]]
  positive _ := by decide

private def empty : Listed.Row 1 0 2 where
  labels := #v[]
  moves _ := [[]]
  positive _ := by decide

#guard (compile tied 1).out.run (d := tied.menus) (fun _ => ⟨0,by exact Nat.lt_succ_self 0⟩) == 0
#guard (compile empty 1).out.run (d := empty.menus) (fun _ => ⟨0,by exact Nat.lt_succ_self 0⟩) == 1

private def table : Fin 4 → Listed.Row 2 1 4 := fun _ => square

#guard (build table).out.length == 4
#guard (build table).out.all (fun e => e.counts.map Subtype.val == [2,2])
#guard (build table).out.map (fun e => e.program.fallback) == [0,1,2,3]
#guard (build table).cost == 1426
#guard outputSize table == 228

end ATL.Encoding.Guarded.ExamplesATS

namespace ATL.Encoding.Guarded.Compression.CheckMentions

private def r : Program 3 3 :=
  ⟨[(.disj (.atom 1 4) (.neg (.atom 0 0)), 1),(.conj (.atom 1 4) (.atom 1 99), 2)],0⟩
#guard mentions r 0 == [0]
#guard mentions r 1 == [4,4,99]
#guard mentions r 2 == []
#guard formulaSize r == 8
#guard r.size == 11
#guard formulaSize (⟨[],0⟩ : Program 0 1) == 1
example :
    choose (fun _ => 1) r.fallback r.rules = choose (fun _ => 2) r.fallback r.rules := by
  apply invariant
  intro a v
  match a with
  | ⟨0,h⟩ => simp [r,mentions,listed,literals]; omega
  | ⟨1,h⟩ => simp [r,mentions,listed,literals]; omega
  | ⟨2,h⟩ => simp [r,mentions,listed,literals]
  | ⟨n+3,h⟩ => omega
end ATL.Encoding.Guarded.Compression.CheckMentions

namespace ATL.Encoding.Guarded.Compression.CheckRepresentatives

private def wide : ATL.Encoding.Block.Positive := ⟨1000000,by decide⟩
private def narrow : ATL.Encoding.Block.Positive := ⟨3,by decide⟩
#guard (reps wide []).map Fin.val == [0]
#guard (reps wide [9,9,1000000,1000002]).map Fin.val == [4,9,9]
#guard (compress wide [9,9,1000000,1000002]).cost == 47
#guard (reps narrow [0,1,2]).map Fin.val == [0,1,2]
#guard (compress narrow [0,1,2]).cost == 70
#guard (reps narrow [0,0,2,7]).map Fin.val == [1,0,0,2]
#guard (reps narrow [3,4]).map Fin.val == [2]

end ATL.Encoding.Guarded.Compression.CheckRepresentatives

namespace ATL.Encoding.Guarded.Compression.CheckCollect

private def mix : Row 2 0 2 where
  labels := #v[]
  menus _ := ⟨3,by decide⟩
  program := ⟨[(.conj (.atom 0 1) (.disj (.atom 1 4) (.neg (.atom 0 0))),1),
    (.disj (.atom 0 1) (.atom 0 8),0)],0⟩
#guard (gather mix.program 0).out == [1,0,1,8]
#guard (gather mix.program 1).out == [4]
#guard (fetch mix 0).out.map Fin.val == [2,1,0,1]
#guard (fetch mix 1).out.map Fin.val == [1]
#guard (gather mix.program 0).cost == 46

end ATL.Encoding.Guarded.Compression.CheckCollect

namespace ATL.Encoding.Guarded.Compression.CheckAtom
private def xs : List (Fin 3) := [1,2,1]
private def remapped := restrictAtom (0 : Fin 1) 1 xs
#guard remapped.out.eval (fun _ => 0)
#guard !(remapped.out.eval (fun _ => 1))
#guard remapped.out.eval (fun _ => 2)
#guard !(remapped.out.eval (fun _ => 3))
#guard remapped.cost == 19
#guard remapped.out.size == 6
#guard !((restrictAtom (0 : Fin 1) 4 xs).out.eval (fun _ => 2))
#guard !((restrictAtom (0 : Fin 1) 4 ([] : List (Fin 0))).out.eval (fun _ => 0))
end ATL.Encoding.Guarded.Compression.CheckAtom

namespace ATL.Encoding.Guarded.Compression.GuardedRewriteChecks
private def replace (a : Fin 1) (v : Nat) : Bill (Guard 1) := ⟨.atom a (v+1),1⟩
private def input : Program 1 3 :=
  ⟨[(.conj (.atom 0 0) (.neg (.atom 0 1)),0),
    (.disj (.atom 0 0) (.atom 0 1),1)],2⟩
private def output := (rewriteProgram replace input).out
private def run (a : Nat) := choose (fun _ => a) output.fallback output.rules
#guard run 1 == 0
#guard run 2 == 1
#guard run 3 == 2
#guard (rewriteProgram replace input).cost == 30
#guard output.size == 11
end ATL.Encoding.Guarded.Compression.GuardedRewriteChecks

namespace ATL.Encoding.Guarded.CheckPipeline
open Compression
def large := Boundary.constant 3 999999
#guard (normalize large).out.units < 32
#guard (normalize large).out.write.out.length < 48
#guard (ToExplicit.materialize ((normalize large).out.rows (normalize large).out.start)).out.length == 1

def sparse : Input :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,0,fun _ =>
    ⟨#v[true],fun _ => ⟨1000000,by decide⟩,⟨[(.atom 0 999999,1)],0⟩⟩⟩
#guard ((ToExplicit.materialize ((normalize sparse).out.rows (normalize sparse).out.start)).out.map Fin.val) == [0,1]
end ATL.Encoding.Guarded.CheckPipeline
