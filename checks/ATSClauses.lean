import ATL.Complexity.ATSClauseSize

namespace ATL.Complexity.ATSClauses.Tests

private def sat : Instance 3 1 := ⟨fun _ i => (i,true),by decide⟩
private def contra : Instance 1 2 := ⟨fun j _ => (0,j == 0),by decide⟩
private def mixed : Instance 1 1 := ⟨fun _ i => (0,i == 0),by decide⟩

#guard (states 1).length == 9
#guard (table contra).length == 17
#guard (states 1).countP (label sat) == 7
#guard (states 2).countP (label contra) == 14
#guard (menu sat none none).map List.length == [8]
#guard (menu sat none (some 0)).map List.length == [4,4]
#guard (menu contra none (some 0)).map List.length == [2,2]
#guard (menu contra none none).map List.length == [8,8]
#guard (menu sat (some (0,fun _ => false)) (some 0)).map List.length == [1,1]
#guard label mixed (destination mixed (play (fun _ => true) 0))
#guard label mixed (destination mixed (play (fun _ => false) 0))
#guard !label contra (destination contra (play (fun _ => true) 1))
#guard label contra (destination contra (play (fun _ => true) 0))
#guard !label contra (destination contra (play (fun _ => false) 0))

example : (system sat).toModel.Satisfies (.next coalition (.atom 0)) none :=
  (ATSClauses.next sat).mpr ⟨fun _ => true,fun _ => ⟨0,rfl⟩⟩

example : ¬(system contra).toModel.cpre coalition (marked contra) none := by
  intro h
  obtain ⟨v,f⟩ := (predecessor contra).mp h
  obtain ⟨i,a⟩ := f 0
  obtain ⟨j,b⟩ := f 1
  exact ((by decide) : true ≠ false) ((show v 0 = true from a).symm.trans b)

end ATL.Complexity.ATSClauses.Tests
