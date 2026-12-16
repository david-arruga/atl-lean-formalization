import ATL.Complexity.WorkChoice

/-! Inspect one stored child bit only at an original vertex.
For safety the responder searches for a violation. -/
namespace ATL.Complexity.WorkTarget
open WordISA WordPath IndexMemory IndexBuild PendingStack WorkCode
variable (a : Args) (g : Store) (child : Bank) (player : Bool)
  (t : Fin a.q → Bool) {B : Nat}
open WorkChoice

theorem dispatch (v : Bool) (w : Work) (f : File) (one : 1 ≤ B) :
    Path (cpu a player) B ⟨.test,{f with h := v.toNat},memory g child w⟩ 1
      ⟨if (if player then !v else v) then .mark else owner (!player),
        {f with h := v.toNat},memory g child w⟩ := by
  cases player <;> cases v <;>
    first | exact .step rfl ⟨one,one⟩ (.refl _) |
            exact .step rfl ⟨Nat.zero_le _,one⟩ (.refl _) |
            exact .step rfl ⟨Nat.zero_le _,Nat.zero_le _⟩ (.refl _)

theorem original (w : Work) (f : File) (h : Ready a child t B) (lt : f.u < a.q)
    (p : w.pending f.u ≤ B) (d : g.out.degree f.u ≤ B) :
    ∃ n ≤ 6, ∃ z, Guard g child z w f (test a g player t w f.u) ∧
      Path (cpu a player) B ⟨.addr,f,memory g child w⟩ n z := by
  let i : Fin a.q := ⟨_,lt⟩
  let r := {f with h := (t i).toNat}
  have cap := h.space
  have x : f.u ≤ B := by omega
  have l : a.row+f.u ≤ B := by omega
  have b : child (a.row+f.u) = (t i).toNat := h.bits i
  have read : Path (cpu a player) B ⟨.addr,f,memory g child w⟩ 2
      ⟨.test,r,memory g child w⟩ := by
    unfold r
    rw [← b]
    exact .step rfl ⟨show a.row ≤ B by omega,x,l⟩
      (.step rfl ⟨l,Nat.le_trans (Nat.le_of_eq b) (NextOperand.bit _ h.one)⟩ (.refl _))
  have call := join read (dispatch a g child player (t i) w f h.one)
  change Path (cpu a player) B ⟨.addr,f,memory g child w⟩ (2+1) ⟨if goal player t i then PC.mark else owner (!player),r,memory g child w⟩ at call
  rw [test,dif_pos lt]
  by_cases e : goal player t i = true
  · rw [if_pos e] at call
    refine ⟨3,by decide,_,⟨?_,rfl,rfl,rfl⟩,call⟩
    change PC.mark = dest (goal player t i || _)
    rw [e]; rfl
  · rw [if_neg e] at call
    obtain ⟨n,k,z,c,v⟩ := criterion a g child player w r (!player) x p d
    refine ⟨2+1+n,by omega,z,?_,join call v⟩
    change Guard _ _ _ _ _ (goal player t i || _)
    rw [Bool.eq_false_iff.mpr e,Bool.false_or]
    exact c

end ATL.Complexity.WorkTarget
