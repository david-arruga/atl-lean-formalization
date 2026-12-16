import ATL.Complexity.WalkCode

namespace ATL.Complexity.WalkLeaf
open WordPath WordISA WalkCode
variable {q B : Nat} (d : PrefixMachine.Config q)
local notation "A" => cpu d

theorem fetch (f : File) (m : Mem) (e : m.rows = ports d)
    (h : f.h ≤ B) (k : q ≤ B) :
    Path A B ⟨.target,f,m⟩ 1
      ⟨.last,{f with src := EndpointLeaf.target d.row f.h},m⟩ := by
  have a := Nat.le_trans (Nat.le_of_lt d.row.src.isLt) k
  have b : m.rows.item f.h ≤ B := by
    rw [e]; exact Nat.le_trans (Nat.le_of_lt (Fin.isLt _)) k
  unfold cpu EndpointLeaf.target
  cases d.row.keep
  · exact .step rfl ⟨a,Nat.zero_le _,a⟩ (.refl _)
  · refine .step rfl ⟨h,b⟩ ?_
    change Path (WordISA.machine (args d) (code true)) B ⟨.last,{f with src := m.rows.item f.h},m⟩ _ _
    rw [e]; exact .refl _

theorem leaf (t : PrefixMachine.Stack) (s : EndpointLeaf.Sink) (b : Nat) (r : File)
    (h : PrefixMachine.legal d B ⟨.down 0 b,t,s⟩) :
    ∃ f, Path A B (encode d ⟨.down 0 b,t,s⟩ r) 10
      (encode d ⟨.up 0,t,EndpointLeaf.leaf d.row s b⟩ f) := by
  obtain ⟨hb,hv,hq,hp,hy,hl,hm,ha⟩ := h
  have a : d.row.src.val ≤ B := Nat.le_trans (Nat.le_of_lt d.row.src.isLt) hq
  have x : EndpointLeaf.target d.row s.pos ≤ B := by
    unfold EndpointLeaf.target; split
    · exact Nat.le_trans (Nat.le_of_lt (Fin.isLt _)) hq
    · exact a
  have l : s.c.left ≤ B := by omega
  have o : 1 ≤ B := by omega
  refine ⟨{r with j := b, src := EndpointLeaf.target d.row s.pos, dst := d.row.base+b},
    .step rfl ⟨Nat.zero_le _,Nat.zero_le _⟩
    (.step rfl ⟨show d.row.m ≤ B by omega,l,ha⟩
    (.step rfl ⟨show d.row.base ≤ B by omega,hb,hv⟩
    (.step rfl ⟨ha,a⟩ (.step rfl ⟨ha,hv⟩ (.step rfl ⟨l,hv⟩ ?_)))))⟩
  refine join (m := 3) (fetch d _ _ rfl (show s.pos ≤ B by omega) hq) ?_
  exact .step rfl ⟨l,x⟩ (.step rfl ⟨show s.pos ≤ B by omega,o,show s.pos+1 ≤ B by omega⟩
    (.step rfl ⟨l,o,show s.c.left-1 ≤ B by omega⟩ (.refl _)))

theorem slots (s : EndpointLeaf.Sink) (b j : Nat) (h : 0 < d.row.m) :
    let a := (EndpointLeaf.leaf d.row s b).c.mem
    let r := s.c.left
    let v := d.row.base+b
    EndpointSlice.atSlot a (d.row.m+r) = (d.row.src.val,v) ∧
    EndpointSlice.atSlot a r = (v,EndpointLeaf.target d.row s.pos) ∧
    (j ≠ r → j ≠ d.row.m+r → EndpointSlice.atSlot a j = EndpointSlice.atSlot s.c.mem j) := by
  simp only [EndpointLeaf.leaf,EndpointPair.push,EndpointSlice.read]
  simp [Nat.ne_of_gt h]
  intros; simp_all

end ATL.Complexity.WalkLeaf
