import ATL.Complexity.WorkCanonical

/-! A complete primitive worklist call, including its initial size
load. The result is a bank of canonical bits for every vertex. -/
namespace ATL.Complexity.WorkFinish
open WordISA WordPath IndexMemory IndexBuild PendingStack WorkCode
variable (a : Args) (g : Store) (child : Bank) (player : Bool)
  (t : Fin a.q → Bool) {B : Nat}

def start (w : Work) : Config := ⟨.start,zero,memory g child w⟩
def fuel := 17*(3*a.n+2*a.e+2)+1
def run (w : Work) := execute (cpu a player) (fuel a) (start g child w)

def marks (es : WorklistMap.Edges a.n) (i : Fin a.n) :=
  (Attractor.Indexed.solve es (SparseSolve.owner a.q player)
    (SparseSolve.target (goal player t))).counters.seen i

theorem path (w : Work) (es : WorklistMap.Edges a.n) (len : es.length = a.e)
    (layout : Correct g es) (room : a.n+a.e ≤ B) (h : Ready a child t B) :
    ∃ d ≤ fuel a, ∃ f z, Path (cpu a player) B (start g child w) d
        ⟨.done,f,memory g child z⟩ ∧
      ∀ i : Fin a.n, z.seen i.val = (marks a player t es i).toNat := by
  obtain ⟨n,k,z,p,e⟩ := CounterSolve.solveAll es g (SparseSolve.owner a.q player)
    (SparseSolve.target (goal player t)) B layout (by omega) w
  have good : WorkCanonical.Good a.n ⟨.init a.n,w⟩ :=
    fun j l lt => False.elim (Nat.not_lt_of_ge l lt)
  have last := WorkCanonical.final _ _ _ p good
  obtain ⟨r,l,f,u⟩ := WorkSimulation.path a g child player t h p zero
  have size : a.n ≤ B := by omega
  refine ⟨r+1,by unfold fuel; omega,f,z,.step rfl ⟨size,Nat.zero_le _,size⟩ u,?_⟩
  intro i
  have m : z.seen i.val = 1 ↔ marks a player t es i = true := e i
  have sl : z.seen i.val ≤ 1 := last i.val (Nat.zero_le _) i.isLt
  cases eq : marks a player t es i <;> simp [eq] at m ⊢ <;> omega

theorem complete (w : Work) (es : WorklistMap.Edges a.n) (len : es.length = a.e)
    (layout : Correct g es) (room : a.n+a.e ≤ B) (h : Ready a child t B) :
    ∀ i : Fin a.n, (run a g child player w).m.ids i.val = (marks a player t es i).toNat := by
  obtain ⟨_,l,_,_,p,r⟩ := path a g child player t w es len layout room h
  rw [run,stops p rfl l]
  exact r

end ATL.Complexity.WorkFinish
