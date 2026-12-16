import ATL.Complexity.BooleanEntry

/-! Child reads precede the output store. The bit invariant justifies
one minus the child word for negation. -/
namespace ATL.Complexity.BooleanPoint
open WordISA WordPath IndexMemory BooleanCode
variable (a : Args) (m : Mem) (k : Kind) {B : Nat}

theorem cell (h : Valid a m k B) (i : Fin a.q) (j : Nat) (l : 0 < j) (hi : j ≤ arity k) :
    offset a m j ≤ B ∧ offset a m j+i.val ≤ B ∧ m.bits (offset a m j+i.val) ≤ 1 := by
  have := earlier a m k h j l hi
  have := h.space
  exact ⟨by omega,by omega,h.bits _ (by omega)⟩

def firstPC : PC := match k with | .atom => .label | _ => .addr

theorem point (h : Valid a m k B) (i : Fin a.q) (f : File) (idx : f.i = i.val)
    (s : same a m k f) :
    ∃ n ≤ 6, ∃ y, Path (cpu a k) B ⟨.test,f,m⟩ n
      ⟨.offset,{f with h := y,v := (value a m k i).toNat},m⟩ := by
  have := h.space
  have := h.row
  have o : 1 ≤ B := by omega
  have q : a.q ≤ B := by omega
  have l : f.i ≤ B := by omega
  have tick : (cpu a k).tick ⟨.test,f,m⟩ =
      ⟨firstPC k,f,m⟩ := by
    change (⟨if f.i < a.q then (firstPC k)
      else PC.install,f,m⟩ : State PC) = _
    rw [if_pos (show f.i < a.q by omega)]
  cases k with
  | atom =>
    have b := h.label i.val i.isLt
    have e : (value a m .atom i).toNat = m.input.keys f.i := by
      rw [idx,value]
      generalize m.input.keys _ = x at b ⊢
      have : x = 0 ∨ x = 1 := by omega
      rcases this with z | z <;> rw [z] <;> rfl
    refine ⟨2,by decide,f.h,.step rfl ⟨l,q⟩ ?_⟩
    rw [tick,e]
    exact .step rfl ⟨l,show m.input.keys f.i ≤ B by rw [idx]; omega⟩ (.refl _)
  | neg =>
    obtain ⟨b,c,d⟩ := cell a m _ h i 1 (by decide) (by decide)
    have src : f.src = offset a m 1 := s.2.2.1
    have e : (value a m .neg i).toNat = 1-m.bits (f.src+f.i) := by
      rw [src,idx,value]
      generalize m.bits _ = x at d ⊢
      have : x = 0 ∨ x = 1 := by omega
      rcases this with z | z <;> rw [z] <;> rfl
    rw [← src,← idx] at c d
    rw [← src] at b
    refine ⟨4,by decide,m.bits (f.src+f.i),.step rfl ⟨l,q⟩ ?_⟩
    rw [tick,e]
    have v := Nat.le_trans d o
    exact .step rfl ⟨b,l,c⟩ (.step rfl ⟨c,v⟩
      (.step rfl ⟨o,v,show 1-m.bits (f.src+f.i) ≤ B by omega⟩ (.refl _)))
  | disj =>
    obtain ⟨b,c,d⟩ := cell a m _ h i 1 (by decide) (by decide)
    obtain ⟨u,v,w⟩ := cell a m _ h i 2 (by decide) (by decide)
    have src : f.src = offset a m 1 := s.2.2.1
    have rhs : f.u = offset a m 2 := s.2.1
    have bit := NextOperand.bit (value a m .disj i) o
    rw [← src] at b
    rw [← rhs] at u
    rw [← src,← idx] at c d
    rw [← rhs,← idx] at v w
    refine ⟨6,by decide,m.bits (f.src+f.i),.step rfl ⟨l,q⟩ ?_⟩
    rw [tick,value,← src,← rhs,← idx]
    rw [value,← src,← rhs,← idx] at bit
    have x := Nat.le_trans d o
    have y := Nat.le_trans w o
    exact .step rfl ⟨b,l,c⟩ (.step rfl ⟨c,x⟩ (.step rfl ⟨u,l,v⟩
      (.step rfl ⟨v,y⟩ (.step rfl ⟨x,y,bit⟩ (.refl _)))))

end ATL.Complexity.BooleanPoint
