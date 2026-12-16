import ATL.Complexity.BooleanCode

/-! Resolve the live handles once per instruction. No stack read is
needed for a leaf, including an atom at height zero. -/
namespace ATL.Complexity.BooleanEntry
open WordISA WordPath IndexMemory BooleanCode
variable (a : Args) (m : Mem) (k : Kind) {B : Nat}

theorem address (h : Valid a m k B) (i : Nat) (l : 0 < i) (hi : i ≤ arity k) :
    a.top-i ≤ B ∧ m.ids (a.top-i) ≤ B ∧ offset a m i ≤ B := by
  have := h.live
  have := h.depth
  have := h.row
  have := h.space
  have := h.refs (a.top-i) (by omega)
  have := earlier a m k h i l hi
  omega

theorem path (h : Valid a m k B) :
    ∃ n ≤ 8, Path (cpu a k) B ⟨.start,zero,m⟩ n ⟨.test,regs a m k,m⟩ := by
  have := h.row
  have := h.depth
  have := h.space
  have o : 1 ≤ B := by omega
  have q : a.q ≤ B := by omega
  have r : a.row ≤ B := by omega
  have l : a.top ≤ B := by omega
  have d : dest a ≤ B := by omega
  have last : Path (cpu a k) B ⟨.dest,{regs a m k with dst := 0},m⟩ 2
      ⟨.test,regs a m k,m⟩ :=
    .step rfl ⟨r,q,d⟩ (.step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (.refl _))
  cases k with
  | atom => exact ⟨3,by decide,.step rfl ⟨l,Nat.zero_le _,l⟩ last⟩
  | neg =>
    obtain ⟨u,v,b⟩ := address a m _ h 1 (by decide) (by decide)
    exact ⟨5,by decide,.step rfl ⟨l,o,u⟩
      (.step rfl ⟨u,v⟩ (.step rfl ⟨v,q,b⟩ last))⟩
  | disj =>
    obtain ⟨u,v,b⟩ := address a m _ h 1 (by decide) (by decide)
    obtain ⟨x,y,z⟩ := address a m _ h 2 (by decide) (by decide)
    exact ⟨8,by decide,.step rfl ⟨l,o,u⟩ (.step rfl ⟨u,v⟩ (.step rfl ⟨v,q,b⟩
      (.step rfl ⟨u,o,x⟩ (.step rfl ⟨x,y⟩ (.step rfl ⟨y,q,z⟩ last)))))⟩

end ATL.Complexity.BooleanEntry
