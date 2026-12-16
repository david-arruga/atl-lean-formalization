import ATL.Complexity.WorkSeed

/-! A vertex controlled by the attracting side needs one delivered
edge. A vertex of the other side needs zero remaining edges. -/
namespace ATL.Complexity.WorkChoice
open WordISA WordPath IndexMemory IndexBuild PendingStack WorkCode
variable (a : Args) (g : Store) (child : Bank) (player : Bool)
  (t : Fin a.q → Bool) {B : Nat}

def eligible (w : Work) (x : Nat) (any : Bool) :=
  if any then decide (w.pending x < g.out.degree x) else w.pending x == 0

def test (w : Work) (x : Nat) :=
  if h : x < a.q then goal player t ⟨x,h⟩ || eligible g w x (!player)
  else eligible g w x player

def dest (b : Bool) : PC := if b then .mark else .pop

theorem take (w : Work) (x : Nat) (lt : x < a.n) :
    CounterKernel.take g (SparseSolve.owner (n := a.n) a.q player)
      (SparseSolve.target (goal player t)) w x =
      ((w.seen x == 0) && test a g player t w x) := by
  by_cases h : x < a.q <;>
    simp [CounterKernel.take,CounterKernel.extend,SparseSolve.owner,SparseSolve.target,
      test,eligible,lt,h]

def Guard (z : Config) (w : Work) (f : File) (b : Bool) :=
  z.pc = dest b ∧ z.f.i = f.i ∧ z.f.u = f.u ∧ z.m = memory g child w

theorem criterion (w : Work) (f : File) (any : Bool)
    (x : f.u ≤ B) (p : w.pending f.u ≤ B) (d : g.out.degree f.u ≤ B) :
    ∃ n ≤ 3, ∃ z, Guard g child z w f (eligible g w f.u any) ∧
      Path (cpu a player) B ⟨owner any,f,memory g child w⟩ n z := by
  cases any with
  | false =>
    refine ⟨2,by decide,_,?_,.step rfl ⟨x,p⟩ (.step rfl ⟨Nat.zero_le _,p⟩ (.refl _))⟩
    refine ⟨?_,rfl,rfl,rfl⟩
    change (if 0 < w.pending f.u then PC.pop else PC.mark) = _
    by_cases h : w.pending f.u = 0
    · simp [dest,eligible,h]
    · simp [dest,eligible,h,show 0 < w.pending f.u by omega]
  | true =>
    refine ⟨3,by decide,_,?_,.step rfl ⟨x,p⟩ (.step rfl ⟨x,d⟩ (.step rfl ⟨p,d⟩ (.refl _)))⟩
    refine ⟨?_,rfl,rfl,rfl⟩
    change (if w.pending f.u < g.out.degree f.u then PC.mark else PC.pop) = _
    simp [dest,eligible]

end ATL.Complexity.WorkChoice
