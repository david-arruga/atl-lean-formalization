import ATL.Complexity.WalkBranch

namespace ATL.Complexity.WalkTrace
open WordPath WordISA WalkCode
variable {q B : Nat} (d : PrefixMachine.Config q)
local notation "A" => cpu d

theorem loop (t : PrefixMachine.Stack) (s : EndpointLeaf.Sink) (n b i : Nat) (r : File)
    (h : PrefixMachine.legal d B ⟨.loop n b i,t,s⟩) :
    ∃ k ≤ 11, ∃ f, Path A B (encode d ⟨.loop n b i,t,s⟩ r) k
      (encode d (PrefixMachine.tick d ⟨.loop n b i,t,s⟩) f) := by
  obtain ⟨hn,x,y,hb,le,hr,g⟩ := h
  have l := Nat.le_trans x y
  have hi := Nat.le_trans le hr
  have e : (ports d).degree (n-1) = (d.dir n).radix := by
    simp only [ports,Nat.sub_add_cancel hn]
  let f : File := ⟨n,b,i,s.c.left,s.pos,(d.dir n).radix,n-1⟩
  have z : n-1 ≤ B := by omega
  have p : Path A B (encode d ⟨.loop n b i,t,s⟩ r) 3
      ⟨if i < (d.dir n).radix then .rank else .up,f,memory d t s⟩ := by
    unfold f; rw [← e]
    have a : (ports d).degree (n-1) ≤ B := by rw [e]; exact hr
    exact .step rfl ⟨l,show 1 ≤ B by omega,z⟩ (.step rfl ⟨z,a⟩
      (.step rfl ⟨hi,a⟩ (.refl _)))
  simp only [PrefixMachine.tick]
  by_cases eq : i = (d.dir n).radix
  · rw [if_pos eq]
    rw [if_neg (by omega)] at p
    exact ⟨3,by decide,f,p⟩
  · rw [if_neg eq]
    rw [if_pos (by omega)] at p
    obtain ⟨a,c,v⟩ := g eq
    obtain ⟨k,l',u,w⟩ := WalkBranch.child d t s n b i hn l hb hi hr
      (Nat.le_trans (Nat.le_of_lt a) c) v
    exact ⟨3+k,by omega,u,join p w⟩

theorem single (z : PrefixMachine.State) (r : File) (h : PrefixMachine.legal d B z) :
    ∃ k ≤ 11, ∃ f, Path A B (encode d z r) k (encode d (PrefixMachine.tick d z) f) := by
  obtain ⟨pc,t,s⟩ := z
  cases pc with
  | down n b =>
    cases n with
    | zero =>
      obtain ⟨f,w⟩ := WalkLeaf.leaf d t s b r h
      exact ⟨10,by decide,f,w⟩
    | succ n => exact ⟨2,by decide,r,WalkReturn.enter d t s n b r h.1⟩
  | loop n b i => exact loop d t s n b i r h
  | up n => exact WalkReturn.ascend d t s n r h
  | done => exact False.elim h

theorem path {z y : PrefixMachine.State} {n : Nat}
    (h : Path (PrefixMachine.machine d) B z n y) (r : File) :
    ∃ k ≤ 11*n, ∃ f, Path A B (encode d z r) k (encode d y f) := by
  induction h generalizing r with
  | refl => exact ⟨0,Nat.zero_le _,r,.refl _⟩
  | @step z y n _ ok _ ih =>
    obtain ⟨a,l,u,w⟩ := single d z r ok
    obtain ⟨b,e,f,p⟩ := ih u
    exact ⟨a+b,by omega,f,join w p⟩

end ATL.Complexity.WalkTrace
