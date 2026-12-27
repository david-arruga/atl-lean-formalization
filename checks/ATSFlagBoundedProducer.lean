import ATL.Complexity.ATSFlagBoundedProducer

namespace ATL.Complexity.ATSRetained.Family.Tests
open Encoding ATSClauses ATSVerifier ATSVerifier.Family

private def f : CNF.Form 2 := [[],[(1,true)],[(0,true),(0,false)]]

#guard CNF.volume f == 6
#guard CNF.count f == 10
#guard CNF.variables f == 9
#guard table (CNF.translate f) == groups 6 0 f ++ [triple (CNF.taut 2 6)]
#guard table (CNF.translate ([] : CNF.Form 0)) == [triple (CNF.taut 0 0)]
#guard (group 6 0 ([] : List (CNF.Lit 2))).length == 2
#guard prefixOf [] == [false]
#guard prefixOf [true,false] == [true,true,false,true,false]
#guard (slot 0 [true,false] (H:=0) 3).val == 0
#guard (slot 2 [true,false] (H:=0) 3).val == 1
#guard (Choice.pick 3 2).map (fun l => (l.1.val,l.2)) == [(0,true),(1,true),(2,true)]
#guard (Choice.gate (m:=2) (by decide : 2 ≤ 2) (0 : Fin 3) f).map
  (fun c => c.map (fun l => (l.1.val,l.2))) ==
    [[(0,false)],[(0,false),(4,true)],[(0,false),(3,true),(3,false)]]

example {L : Language} (h : InNP L) : HardWriter.Reduces L ATSOnWords.Pre := by
  obtain ⟨f,t,r⟩ := boundedHard h
  exact ⟨f,t,fun w => (r w).2.1⟩

example {L : Language} (h : InNP L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w, ATSOnWords.Promised (f w) ∧
      (ATSOnWords.Holds (f w) ↔ L w) := by
  obtain ⟨f,t,r⟩ := boundedHard h
  exact ⟨f,t,fun w => ⟨(r w).1,(r w).2.2⟩⟩

end ATL.Complexity.ATSRetained.Family.Tests
