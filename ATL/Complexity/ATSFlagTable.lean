import ATL.Complexity.ATSFlagMenus
import ATL.Complexity.ATSChallengerSource
import ATL.Complexity.ATSFlagTargets

/-! Any physically generated array of triples suffices for the whole
bounded game. The two rows below use different tests at every action. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses ATSFlagScan
variable {X : Type} {C : Context X} {m n : X → Nat}
  {g : (x : X) → Instance (m x) (n x)}

theorem line (a : Available C g) {s : (x : X) → State (n x)}
    (l : Bit C (fun x => label (g x) (s x)))
    (h : Emit C (fun x => ATSFlagScan.menu (One.moves (g x) (s x) none)))
    (v : Emit (extend a.vars) (fun t =>
      ATSFlagScan.menu (One.moves (g t.1) (s t.1) (some t.2)))) :
    Emit C (fun x => row (One.line (g x) (s x))) := by
  simp only [ATSFlagScan.row,One.line,players,List.map_cons,List.map_map,pack_cons]
  apply append (frame l)
  apply tag
  apply append h
  simp only [pack,List.flatMap_map]
  exact append (enumerate a.vars (f:=fun x i =>
    true :: ATSFlagScan.menu (One.moves (g x) (s x) (some i))) (tag v)) (fixed C [false])

theorem rootLine (a : Available C g)
    (h : Emit C (fun x => ATSFlagScan.menu (One.moves (g x) none none))) :
    Emit C (fun x => row (One.line (g x) none)) := by
  apply line a (s:=fun _ => none) (letter C false) h
  have v := variableAction (a.up a.vars) (k:=fun t => t.2) (index a.vars)
  exact two (v false) (v true)

theorem sinkLine (a : Available C g) {j : (x : X) → Fin (n x)}
    (p : Num C (fun x => (j x).val)) (b : Pattern) :
    Emit C (fun x => row (One.line (g x) (some (j x,b)))) := by
  have u := sink a.count (j:=j) p b
  apply line a (s:=fun x => some (j x,b)) (a.label (j:=j) p b)
  · exact challengeMenu a.count (f:=fun x _ => self (j x) b) (lift a.count u)
  · exact two (C:=extend a.vars) (x:=fun t => self (j t.1) b) (y:=fun t => self (j t.1) b)
      (lift a.vars u) (lift a.vars u)

theorem allRows (a : Available C g)
    (h : Emit C (fun x => ATSFlagScan.menu (One.moves (g x) none none))) :
    Emit C (fun x => bits (clause (g x))) := by
  simp only [bits,clause,pack,List.flatMap_map]
  apply append _ (fixed C [false])
  apply statesPass a.count (f:=fun x s => true :: row (One.line (g x) s))
  · exact tag (rootLine a h)
  · intro b
    exact tag (sinkLine (a.up a.count) (j:=fun t => t.2) (index a.count) b)

theorem fromTable {n a : Nat} (M : Machine n a) (k d : Nat)
    (h : Writes 0 k (ATSVerifier.Family.exponent k d)
      (fun w => Access.sequence id (table (CNF.translate (ATSPrintDimensions.clauses M k d w))))) :
    Writes 0 k (ATSVerifier.Family.exponent k d) (bits ∘ oneRowsOfFlags M k d) := by
  let C := source 0 k (ATSVerifier.Family.exponent k d)
  let f := ATSPrintDimensions.clauses M k d
  have ready : Available C (m:=fun w => CNF.variables (f w)) (n:=fun w => CNF.count (f w))
      (fun w => CNF.translate (f w)) :=
    ⟨(source_iff _ _ _ _).mpr (sizes M k d).2,(source_iff _ _ _ _).mpr (sizes M k d).1,
      (source_iff _ _ _ _).mpr h⟩
  exact (source_iff _ _ _ _).mp (allRows ready
    ((source_iff _ _ _ _).mpr (challenger_source M k d)))

end ATL.Complexity.ATSRetained.Family
