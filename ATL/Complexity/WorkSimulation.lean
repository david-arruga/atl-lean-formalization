import ATL.Complexity.WorkPop

/-! Simulate the counter kernel on the same instruction set as X.
The translation retains every active stack and notification cursor. -/
namespace ATL.Complexity.WorkSimulation
open WordISA WordPath IndexMemory IndexBuild PendingStack WorkCode
variable (a : Args) (g : Store) (child : Bank) (player : Bool)
  (t : Fin a.q → Bool) {B : Nat}
local notation "M" => model a g player t

theorem single (h : Ready a child t B) (s : CounterKernel.State) (f : File)
    (live : (M).halt s = false) (ok : (M).legal B s) :
    ∃ n ≤ 17, ∃ r, Path (cpu a player) B (encode g child s f) n
      (encode g child ((M).tick s) r) := by
  obtain ⟨pc,w⟩ := s
  cases pc with
  | done => contradiction
  | init i =>
    cases i with
    | zero =>
      change a.n ≤ B at ok
      exact ⟨2,by decide,f,.step rfl ⟨Nat.zero_le _,Nat.zero_le _⟩
        (.step rfl ⟨ok,Nat.zero_le _,ok⟩ (.refl _))⟩
    | succ i =>
      change i < a.n ∧ a.n ≤ B ∧ g.out.degree i ≤ B at ok
      exact ⟨7,by decide,WorkSeed.init a g child player w f i h.one ok.1 ok.2.1 ok.2.2⟩
  | pop i =>
    cases i with
    | zero => exact ⟨1,by decide,{f with i := 0},.step rfl ⟨Nat.zero_le _,Nat.zero_le _⟩ (.refl _)⟩
    | succ i => exact WorkPop.pop a g child player t w f i h ok
  | sendRow j v k =>
    cases j with
    | zero => exact ⟨1,by decide,{f with j := 0,v := v},.step rfl
        ⟨Nat.zero_le _,Nat.zero_le _⟩ (.refl _)⟩
    | succ j => exact ⟨8,by decide,WorkSeed.send a g child player t w f j v k h.one ok⟩

theorem path {s y : CounterKernel.State} {d : Nat} (h : Ready a child t B)
    (p : Path M B s d y) (f : File) :
    ∃ n ≤ 17*d, ∃ r, Path (cpu a player) B (encode g child s f) n (encode g child y r) := by
  induction p generalizing f with
  | refl => exact ⟨0,Nat.zero_le _,f,.refl _⟩
  | step live ok _ ih =>
    obtain ⟨k,l,r,v⟩ := single a g child player t h _ f live ok
    obtain ⟨u,b,z,p⟩ := ih r
    exact ⟨k+u,by rw [Nat.mul_succ]; omega,z,join v p⟩

end ATL.Complexity.WorkSimulation
