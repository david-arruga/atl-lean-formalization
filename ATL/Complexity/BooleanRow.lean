import ATL.Complexity.BooleanPoint

/-! A partially written result agrees with the incoming bit bank
below the fresh offset. That prefix contains every possible child. -/
namespace ATL.Complexity.BooleanRow
open WordISA WordPath IndexMemory BooleanCode
variable (a : Args) (m : Mem) (k : Kind) {B : Nat}

theorem stable (h : Valid a m k B) (b : Bank) (eq : ∀ j, j < dest a → b j = m.bits j)
    (i : Fin a.q) : value a {m with bits := b} k i = value a m k i := by
  have r (j : Nat) (l : 0 < j) (hi : j ≤ arity k) :
      b (offset a m j+i.val) = m.bits (offset a m j+i.val) := by
    have := earlier a m k h j l hi
    exact eq _ (by omega)
  cases k with
  | atom => rfl
  | neg =>
    change (!(b (offset a m 1+i.val) == 1)) = _
    rw [r 1 (by decide) (by decide)]; rfl
  | disj =>
    change (b (offset a m 1+i.val) == 1 || b (offset a m 2+i.val) == 1) = _
    rw [r 1 (by decide) (by decide),r 2 (by decide) (by decide)]; rfl

theorem single (h : Valid a m k B) (i : Fin a.q) (f : File) (idx : f.i = i.val)
    (s : same a m k f) :
    let b := put m.bits (dest a+i.val) (value a m k i).toNat
    ∃ n ≤ 9, ∃ g, g.i = i.val+1 ∧ same a m k g ∧
      Path (cpu a k) B ⟨.test,f,m⟩ n ⟨.test,g,{m with bits := b}⟩ := by
  obtain ⟨n,l,y,p⟩ := BooleanPoint.point a m k h i f idx s
  have := h.row
  have := h.space
  have dst := s.2.2.2
  have o : 1 ≤ B := by omega
  have ad : f.dst+f.i ≤ B := by omega
  have b := NextOperand.bit (value a m k i) o
  have u : f.i ≤ B := by omega
  refine ⟨n+3,by omega,{f with i := f.i+1,h := f.dst+f.i,v := (value a m k i).toNat},
    by dsimp; omega,s,join p ?_⟩
  have eq : dest a+i.val = f.dst+f.i := by rw [dst,idx]
  rw [eq]
  exact .step rfl ⟨show f.dst ≤ B by omega,u,ad⟩ (.step rfl ⟨ad,b⟩
    (.step rfl ⟨u,o,show f.i+1 ≤ B by omega⟩ (.refl _)))

theorem loop (h : Valid a m k B) (n : Nat) (hn : n ≤ a.q) :
    ∃ d ≤ 9*n, ∃ (f : File) (b : Bank), f.i = n ∧ same a m k f ∧
      (∀ i : Fin a.q, i.val < n → b (dest a+i.val) = (value a m k i).toNat) ∧
      NextSweep.Frame m.bits b (dest a) (dest a+n) ∧
      Path (cpu a k) B ⟨.test,regs a m k,m⟩ d ⟨.test,f,{m with bits := b}⟩ := by
  induction n with
  | zero =>
    exact ⟨0,Nat.zero_le _,regs a m k,m.bits,rfl,⟨rfl,rfl,rfl,rfl⟩,by simp,fun _ _ => rfl,.refl _⟩
  | succ n ih =>
    obtain ⟨d,l,f,b,idx,s,r,o,p⟩ := ih (by omega)
    have eq (j) (lt : j < dest a) := o j (.inl lt)
    have v : Valid a {m with bits := b} k B :=
      ⟨h.live,h.depth,h.row,h.space,h.refs,fun j lt => Nat.le_trans (Nat.le_of_eq (eq j lt)) (h.bits j lt),h.label⟩
    let i : Fin a.q := ⟨n,hn⟩
    obtain ⟨u,t,g,c,e,z⟩ := single a _ k v i f idx s
    rw [stable a m k h b eq i] at z
    refine ⟨d+u,by rw [Nat.mul_succ]; omega,g,_,c,e,?_,?_,join p z⟩
    · intro y ly
      rw [put]
      by_cases a' : y.val = n
      · rw [show y = i from Fin.ext a',if_pos rfl]
      · rw [if_neg (by simp only [i]; omega)]
        exact r _ (by omega)
    · intro j lj
      rw [put,if_neg (by simp only [i]; omega)]
      exact o j (by omega)

end ATL.Complexity.BooleanRow
