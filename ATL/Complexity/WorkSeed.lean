import ATL.Complexity.WorkCode

/-! Initialise each stack slot and counter, then deliver one incoming
occurrence at a time. Natural subtraction is the machine operation. -/
namespace ATL.Complexity.WorkSeed
open WordISA WordPath IndexMemory IndexBuild PendingStack WorkCode
variable (a : Args) (g : Store) (child : Bank) (player : Bool)
  (t : Fin a.q → Bool) {B : Nat}

theorem init (w : Work) (f : File) (i : Nat) (one : 1 ≤ B)
    (lt : i < a.n) (size : a.n ≤ B) (d : g.out.degree i ≤ B) :
    ∃ r, Path (cpu a player) B (encode g child ⟨.init (i+1),w⟩ f) 7
      (encode g child ⟨.init i,CounterKernel.seed g w a.n i⟩ r) := by
  have iv : i ≤ B := by omega
  have l : i+1 ≤ B := by omega
  have x : a.n-i ≤ B := by omega
  exact ⟨{f with u := a.n-i,h := g.out.degree i},
    .step rfl ⟨Nat.zero_le _,l⟩ (.step rfl ⟨l,one,iv⟩
      (.step rfl ⟨iv,Nat.zero_le _⟩ (.step rfl ⟨iv,d⟩ (.step rfl ⟨iv,d⟩
        (.step rfl ⟨size,iv,x⟩ (.step rfl ⟨x,iv⟩ (.refl _)))))))⟩

theorem send (w : Work) (f : File) (j slot k : Nat) (one : 1 ≤ B)
    (ok : (model a g player t).legal B ⟨.sendRow (j+1) slot k,w⟩) :
    ∃ r, Path (cpu a player) B (encode g child ⟨.sendRow (j+1) slot k,w⟩ f) 8
      (encode g child ((model a g player t).tick ⟨.sendRow (j+1) slot k,w⟩) r) := by
  let x := g.incoming.item (j+1)
  change j+1 ≤ B ∧ g.incoming.link (j+1) ≤ B ∧ 0 < slot ∧ slot ≤ k ∧ k ≤ B ∧
    x < a.n ∧ a.n ≤ B ∧ w.pending x ≤ B at ok
  have sl : slot ≤ B := by omega
  have xv : x ≤ B := by omega
  have h : w.pending x ≤ B := by omega
  have d : w.pending x-1 ≤ B := by omega
  exact ⟨{f with u := x,h := w.pending x-1},
    .step rfl ⟨Nat.zero_le _,ok.1⟩ (.step rfl ⟨ok.1,xv⟩
      (.step rfl ⟨xv,h⟩ (.step rfl ⟨h,one,d⟩ (.step rfl ⟨xv,d⟩
        (.step rfl ⟨sl,xv⟩ (.step rfl ⟨sl,one,show slot-1 ≤ B by omega⟩
          (.step rfl ⟨ok.1,ok.2.1⟩ (.refl _))))))))⟩

theorem mark (w : Work) (f : File) (one : 1 ≤ B) (x : f.u ≤ B)
    (ptr : g.incoming.head f.u ≤ B) (cap : f.i+g.incoming.degree f.u ≤ B) :
    let k := f.i+g.incoming.degree f.u
    ∃ r, Path (cpu a player) B ⟨.mark,f,memory g child w⟩ 5
      (encode g child ⟨.sendRow (g.incoming.head f.u) k k,CounterKernel.declare w f.u⟩ r) := by
  have d : g.incoming.degree f.u ≤ B := by omega
  have b : f.i ≤ B := by omega
  exact ⟨{f with h := g.incoming.degree f.u},
    .step rfl ⟨x,one⟩ (.step rfl ⟨x,ptr⟩ (.step rfl ⟨x,d⟩
      (.step rfl ⟨b,d,cap⟩ (.step rfl ⟨cap,Nat.zero_le _,cap⟩ (.refl _)))))⟩

end ATL.Complexity.WorkSeed
