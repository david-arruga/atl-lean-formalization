import ATL.Complexity.WorkTarget

/-! Check the mark before consulting the objective. Repeated pops
of a marked vertex skip the target and both owner tests. -/
namespace ATL.Complexity.WorkDecision
open WordISA WordPath IndexMemory IndexBuild PendingStack WorkCode
variable (a : Args) (g : Store) (child : Bank) (player : Bool)
  (t : Fin a.q → Bool) {B : Nat}
open WorkChoice

theorem decideRow (w : Work) (f : File) (h : Ready a child t B) (x : f.u ≤ B)
    (p : w.pending f.u ≤ B) (d : g.out.degree f.u ≤ B) :
    ∃ n ≤ 7, ∃ z, Guard g child z w f (test a g player t w f.u) ∧
      Path (cpu a player) B ⟨.original,f,memory g child w⟩ n z := by
  have cap := h.space
  have q : a.q ≤ B := by omega
  have tick : (cpu a player).tick ⟨.original,f,memory g child w⟩ =
      ⟨if f.u < a.q then .addr else owner player,f,memory g child w⟩ := rfl
  by_cases e : f.u < a.q
  · obtain ⟨n,k,z,c,v⟩ := WorkTarget.original a g child player t w f h e p d
    refine ⟨n+1,by omega,z,c,.step rfl ⟨x,q⟩ ?_⟩
    rw [tick,if_pos e]; exact v
  · obtain ⟨n,k,z,c,v⟩ := criterion a g child player w f player x p d
    rw [test,dif_neg e]
    refine ⟨n+1,by omega,z,c,.step rfl ⟨x,q⟩ ?_⟩
    rw [tick,if_neg e]; exact v

def accept (w : Work) (x : Nat) :=
  CounterKernel.take g (SparseSolve.owner (n := a.n) a.q player)
    (SparseSolve.target (goal player t)) w x

theorem fresh (w : Work) (f : File) (h : Ready a child t B) (lt : f.u < a.n)
    (size : a.n ≤ B) (seen : w.seen f.u ≤ 1) (p : w.pending f.u ≤ B)
    (d : g.out.degree f.u ≤ B) :
    ∃ n ≤ 9, ∃ z, Guard g child z w f (accept a g player t w f.u) ∧
      Path (cpu a player) B ⟨.seen,f,memory g child w⟩ n z := by
  have x : f.u ≤ B := by omega
  have l := Nat.le_trans seen h.one
  let r := {f with h := w.seen f.u}
  have chk : Path (cpu a player) B ⟨.seen,f,memory g child w⟩ 2
      ⟨if 0 < w.seen f.u then PC.pop else PC.original,r,memory g child w⟩ :=
    .step rfl ⟨x,l⟩ (.step rfl ⟨Nat.zero_le _,l⟩ (.refl _))
  rw [accept,WorkChoice.take _ _ _ _ _ _ lt]
  by_cases e : w.seen f.u = 0
  · rw [if_neg (by omega)] at chk
    obtain ⟨n,k,z,c,v⟩ := decideRow a g child player t w r h x p d
    simp only [e,beq_self_eq_true,Bool.true_and]
    exact ⟨2+n,by omega,z,c,join chk v⟩
  · rw [if_pos (by omega)] at chk
    refine ⟨2,by decide,_,⟨?_,rfl,rfl,rfl⟩,chk⟩
    simp [dest,e]

end ATL.Complexity.WorkDecision
