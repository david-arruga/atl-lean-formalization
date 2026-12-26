import ATL.Complexity.ATSRecountGame
import ATL.Complexity.ATSRecountService
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSRecount.Tests
open Encoding ATSClauses ATSOnWords

private def c : Binary.Triple := fun _ => ([true],true)
private def d : Binary.Triple := fun i => ([],i == 0)
private def word := Binary.printForm [c,d]
private def fee (w : Word) := (translate w).cost - (Binary.translate w).cost

#guard lengthFee ([] : List Word) == 2
#guard lengthFee [[true,true],[],[true]] == 11
#guard lookups (Binary.names [c,d]) [c,d] == 126
#guard dictionary [c,d] == 222
#guard fee [] == 0
#guard fee [false] == 0
#guard fee [false,true] == 0
#guard fee (Binary.printForm [c]) == 100
#guard fee word == 222
#guard (translate word).out == (Binary.translate word).out
#guard (translate word).cost ≤ 65565*(word.length+4)^3

private def empty : CNF.Form 0 := []
private def bot : CNF.Form 0 := [[]]
private def sample : CNF.Form 2 := [[(0,true),(1,false)],[],[(1,true)]]

#guard dimensionsFee empty == 30
#guard dimensionsFee bot == 59
#guard dimensionsFee sample == 135
#guard (fromCNF empty).cost == (CNF.toGame empty).cost + 30
#guard (fromCNF bot).out == (CNF.toGame bot).out
#guard (fromCNF sample).cost == (CNF.toGame sample).cost + 135

open Encoding.Listed.Raw

#guard menuFee x x.start == 56
#guard surcharge x #v[true,false] #v[true,false] x.start == 376
#guard extraTotal x (fun _ => false) == 752
#guard extraTotal x (fun _ => true) == 752

private def halt (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ x => ⟨0,x,.stay⟩⟩

#guard dimensionsFee (ATSVerifier.generate (halt true) 1 0 []).out == 29*1792+6*7040+30

example (w : Word) : Pre (translate w).out ↔ Binary.Yes w := (all_words w).2.1

example (w : Word) (p H : Nat) (h : 2*w.length+1+p ≤ H) :
    Pre (toGame (halt true) H p w).out := by
  apply (game _ _ _ _ h).pre.mpr
  exact ⟨List.replicate p false,List.length_replicate,rfl⟩

example (w : Word) (p H : Nat) (h : 2*w.length+1+p ≤ H) :
    ¬ Holds (toGame (halt false) H p w).out := by
  rw [(game _ _ _ _ h).2]
  rintro ⟨_,_,e⟩
  exact Bool.noConfusion (Option.some.inj (show some false = some true from e))

end ATL.Complexity.ATSRecount.Tests
