import ATL.Complexity.LabelLoop

namespace ATL.Complexity.LabelReturn
open WordISA WordPath IndexMemory LabelCode
variable {flat : Bool} {q p a B : Nat} {s : RegionProgram.State} {b : Bank}
  {f : Fin q → Bool} (h : Ready flat q p a s b f B)
local notation "A" => cpu flat q p a s
include h

theorem detail :
    ∃ z, Path A B (start s b) (time flat q) z ∧ (A).halt z = true ∧
      BooleanReturn.output z = RegionStack.push s.mem s.row f ∧ z.pc = .done ∧ z.f.i = q := by
  have dep := h.depth
  have row := h.row
  have space := h.space
  have top : s.mem.top ≤ B := by omega
  have l : q ≤ B := by omega
  have r : s.row ≤ B := by omega
  have base : s.row*q ≤ B := by omega
  have init : Path A B (start s b) 3 (test s b q 0 0 0 s.mem.bits) := by
    cases flat <;> exact .step rfl ⟨top,Nat.zero_le _,top⟩
      (.step rfl ⟨r,l,base⟩ (.step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (.refl _)))
  obtain ⟨p,_,_⟩ := RegionBank.path s.row f s.mem.bits (s.row+1) (Nat.lt_succ_self _)
  obtain ⟨v,j,g⟩ := LabelLoop.lift h p 0 0
  let m := {memory s b with bits := RegionBank.write s.row f s.mem.bits}
  let y : State BooleanCode.PC :=
    ⟨.done,{regs s q q v j with j := s.mem.top+1},
      {m with ids := put s.mem.ids s.mem.top s.row}⟩
  have exit : Path A B (test s b q q v j m.bits) 3 y := by
    have one : 1 ≤ B := by omega
    have more : s.mem.top+1 ≤ B := by omega
    refine .step (by cases flat <;> rfl) (by cases flat <;> exact ⟨l,l⟩) ?_
    have e : (A).tick (test s b q q v j m.bits) =
        ⟨.install,regs s q q v j,m⟩ := by
      cases flat <;> simp [cpu,BooleanCode.cpu,machine,tick,code,BooleanCode.code,
        test,args,BooleanDispatch.args,val,File.get,regs,m]
    rw [e]
    cases flat <;> exact .step rfl ⟨top,r⟩ (.step rfl ⟨top,one,more⟩ (.refl _))
  rw [time,show width flat*q+6 = 3+width flat*q+3 by omega]
  exact ⟨y,join (join init g) exit,by cases flat <;> rfl,rfl,rfl,rfl⟩

theorem path :
    ∃ z, Path A B (start s b) (time flat q) z ∧ (A).halt z = true ∧
      BooleanReturn.output z = RegionStack.push s.mem s.row f := by
  obtain ⟨z,r,g,v,_⟩ := detail h
  exact ⟨z,r,g,v⟩

end ATL.Complexity.LabelReturn
