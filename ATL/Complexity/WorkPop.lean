import ATL.Complexity.WorkDecision

/-! The winning branch marks once and reserves the full reverse
degree. The rejecting branch keeps the shorter stack. -/
namespace ATL.Complexity.WorkPop
open WordISA WordPath IndexMemory IndexBuild PendingStack WorkCode
variable (a : Args) (g : Store) (child : Bank) (player : Bool)
  (t : Fin a.q → Bool) {B : Nat}
open WorkDecision

theorem pop (w : Work) (f : File) (b : Nat) (h : Ready a child t B)
    (ok : (model a g player t).legal B ⟨.pop (b+1),w⟩) :
    ∃ n ≤ 17, ∃ r, Path (cpu a player) B (encode g child ⟨.pop (b+1),w⟩ f) n
      (encode g child ((model a g player t).tick ⟨.pop (b+1),w⟩) r) := by
  let x := w.stack (b+1)
  let u := {f with i := b,u := x}
  change b+1 ≤ B ∧ x < a.n ∧ a.n ≤ B ∧ w.seen x ≤ 1 ∧ w.pending x ≤ B ∧
    g.out.degree x ≤ B ∧ (accept a g player t w x = true →
      g.incoming.head x ≤ B ∧ b+g.incoming.degree x ≤ B) at ok
  obtain ⟨l,lt,sz,seen,p,d,win⟩ := ok
  have xv : x ≤ B := by omega
  have enter : Path (cpu a player) B (encode g child ⟨.pop (b+1),w⟩ f) 3
      ⟨.seen,u,memory g child w⟩ :=
    .step rfl ⟨Nat.zero_le _,l⟩ (.step rfl ⟨l,xv⟩
      (.step rfl ⟨l,h.one,show b ≤ B by omega⟩ (.refl _)))
  obtain ⟨n,k,⟨pc,r,m⟩,⟨eq,i,y,mw⟩,v⟩ := fresh a g child player t w u h lt sz seen p d
  change pc = WorkChoice.dest (accept a g player t w x) at eq
  change r.i = b at i
  change r.u = x at y
  change m = memory g child w at mw
  subst pc m
  have step : (model a g player t).tick ⟨.pop (b+1),w⟩ =
      if accept a g player t w x then
        ⟨.sendRow (g.incoming.head x) (b+g.incoming.degree x) (b+g.incoming.degree x),
          CounterKernel.declare w x⟩ else ⟨.pop b,w⟩ := rfl
  rw [step]
  by_cases e : accept a g player t w x = true
  · rw [if_pos e]
    rw [WorkChoice.dest,if_pos e] at v
    obtain ⟨z,o⟩ := WorkSeed.mark a g child player w r h.one (by rw [y]; exact xv)
      (by rw [y]; exact (win e).1) (by rw [i,y]; exact (win e).2)
    rw [i,y] at o
    exact ⟨3+n+5,by omega,z,join (join enter v) o⟩
  · rw [if_neg e]
    rw [WorkChoice.dest,if_neg e] at v
    refine ⟨3+n,by omega,r,?_⟩
    have eq : encode g child ⟨.pop b,w⟩ r = ⟨.pop,r,memory g child w⟩ := by rw [← i]; rfl
    rw [eq]; exact join enter v

end ATL.Complexity.WorkPop
