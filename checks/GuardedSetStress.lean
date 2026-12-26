import ATL.Encoding.GuardedSetBuild
namespace ATL.Encoding.Guarded.FromATS.Canonical.Stress
private def words {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 =>
    let w := words alphabet n
    [] :: alphabet.flatMap fun a => w.map (fun xs => a :: xs)

private def checkMenu {q : Nat} (xs : List (List (Fin q))) : Bool :=
  let t := menu xs
  t.out.2 == Listed.Sets.moves xs &&
    t.cost == q*(3*Listed.mass xs+19*xs.length)+14*xs.length+2

private def allSmall (q : Nat) :=
  let ps := words (List.finRange q) 2
  let ms := words ps 4
  (ms.length,ms.all checkMenu)
#guard allSmall 2 == (2801,true)
#guard allSmall 3 == (30941,true)

private def allTrie :=
  let test := words [false,true] 3
  test.all fun u => test.all fun v => test.all fun t =>
    let tr := (Trie.put v (Trie.put u .empty).out.2).out.2
    let a := Trie.put t tr
    a.out.1 == (t == u || t == v) &&
    Trie.has t a.out.2 && Trie.has u a.out.2 && Trie.has v a.out.2
#guard allTrie
end ATL.Encoding.Guarded.FromATS.Canonical.Stress
