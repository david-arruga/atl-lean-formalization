import ATL.Complexity.RootCopy

/-! A q-bit projection takes exactly 5q+4 instructions. No other
output address is changed, including the first slot beyond q. -/
namespace ATL.Complexity.RootProjection
open WordISA WordPath IndexMemory RootCopy
variable (q : Nat) (v : RegionBank.Mem) (w : Bank) {B N : Nat}

theorem loop (cap : base q v+q ≤ B) (idx : v.ids 0 ≤ B)
    (ok : ∀ i, i < q → v.bits (base q v+i) ≤ B) (n : Nat) (hn : n ≤ q) :
    ∃ (f : File) (b : Bank), f.i = n ∧ f.src = base q v ∧
      (∀ j, b j = if j < n then v.bits (base q v+j) else w j) ∧
      Path (cpu q) B (init v w) (5*n+3) ⟨.test,f,memory v b⟩ := by
  induction n with
  | zero => exact ⟨_,w,rfl,rfl,by simp,start q v w idx cap⟩
  | succ n ih =>
    obtain ⟨f,b,k,s,r,p⟩ := ih (by omega)
    obtain ⟨g,i,t,e⟩ := single q v b f s (by omega) cap (ok _ (by omega))
    rw [show 5*(n+1)+3 = 5*n+3+5 by omega]
    refine ⟨g,_,by omega,t,?_,join p e⟩
    intro j
    rw [put,r,k]
    by_cases h : j = n
    · subst j; simp
    · rw [if_neg h]
      by_cases l : j < n
      · rw [if_pos l,if_pos (show j < n+1 by omega)]
      · rw [if_neg l,if_neg (show ¬j < n+1 by omega)]

theorem path {x : Vector Bool q} (h : RegionStack.Holds v N [x]) (bits : RegionHistory.Bits q ⟨N,v⟩)
    (room : N*q+N+1 ≤ B) :
    ∃ f b, Path (cpu q) B (init v w) (5*q+4) ⟨.done,f,memory v b⟩ ∧
      (∀ i : Fin q, b i.val = x[i.val].toNat) ∧ ∀ j, q ≤ j → b j = w j := by
  have ht := RegionStack.height h
  rw [List.length_cons,List.length_nil] at ht
  rw [RegionStack.Holds] at h
  have l := h.2.1
  rw [ht] at l
  change v.ids 0 < N at l
  have z := Nat.mul_le_mul_right q l
  rw [Nat.succ_mul] at z
  change base q v+q ≤ N*q at z
  have ok (i : Nat) (hi : i < q) : v.bits (base q v+i) ≤ 1 := bits _ (by dsimp; omega)
  obtain ⟨f,b,k,_,r,p⟩ := loop q v w (B := B) (by omega) (by omega)
    (fun i hi => Nat.le_trans (ok i hi) (by omega)) q (Nat.le_refl _)
  refine ⟨f,b,join (n := 5*q+3) (m := 1) p (.step rfl ⟨show f.i ≤ B by omega,show q ≤ B by omega⟩ ?_),?_,?_⟩
  · change Path _ _ (⟨if f.i < q then PC.addr else PC.done,f,memory v b⟩ : State PC) 0 _
    rw [if_neg (by omega)]; exact .refl _
  · intro i
    rw [r,if_pos i.isLt]
    have e := congrFun h.2.2.1 i
    simp only [RegionStack.peek,RegionBank.get,ht,SparseEval.read] at e
    rw [← e]
    change v.bits (base q v+i.val) = (v.bits (base q v+i.val) == 1).toNat
    have := ok _ i.isLt
    generalize v.bits _ = y at this ⊢
    have : y = 0 ∨ y = 1 := by omega
    rcases this with e | e <;> rw [e] <;> rfl
  · intro j hj; rw [r,if_neg (by omega)]

end ATL.Complexity.RootProjection
