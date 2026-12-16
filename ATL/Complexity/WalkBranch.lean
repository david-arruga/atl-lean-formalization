import ATL.Complexity.WalkReturn

namespace ATL.Complexity.WalkBranch
open WordPath WordISA WalkCode
variable {q B : Nat} (d : PrefixMachine.Config q)
local notation "A" => cpu d

theorem child (t : PrefixMachine.Stack) (s : EndpointLeaf.Sink) (n b i : Nat)
    (hn : 0 < n) (l : n ≤ B) (hb : b ≤ B) (hi : i ≤ B) (hr : (d.dir n).radix ≤ B)
    (hp : (d.dir n).player ≤ B) (hv : b*(d.dir n).radix+i ≤ B) :
    let x := d.dir n
    let a := d.mask x.player
    ∃ k ≤ 8, ∃ f, Path A B
      ⟨.rank,⟨n,b,i,s.c.left,s.pos,x.radix,n-1⟩,memory d t s⟩ k
      (encode d ⟨.down (n-1) (if a then b*x.radix+i else b),PrefixMachine.save t n b i,s⟩ f) := by
  dsimp only
  have one : 1 ≤ B := by omega
  have sub : n-1 ≤ B := by omega
  have player : (ports d).head (n-1) = (d.dir n).player := by
    simp only [ports,Nat.sub_add_cancel hn]
  have mask : (ports d).link ((ports d).head (n-1)) = (d.mask (d.dir n).player).toNat := by
    rw [player]; rfl
  have bit : (ports d).link ((ports d).head (n-1)) ≤ B := by
    rw [mask]; cases d.mask (d.dir n).player <;> simp <;> omega
  let f : File := ⟨n,b,i,s.c.left,s.pos,(d.dir n).radix,(d.mask (d.dir n).player).toNat⟩
  have front : Path A B
      ⟨.rank,⟨n,b,i,s.c.left,s.pos,(d.dir n).radix,n-1⟩,memory d t s⟩ 4
      ⟨.select,f,memory d (PrefixMachine.save t n b i) s⟩ := by
    refine .step rfl ⟨l,hb⟩ (.step rfl ⟨l,hi⟩
      (.step rfl ⟨sub,show (ports d).head (n-1) ≤ B by rw [player]; exact hp⟩
      (.step rfl ⟨show (ports d).head (n-1) ≤ B by rw [player]; exact hp,bit⟩ ?_)))
    unfold f; rw [← frame,← mask] <;> exact .refl _
  have small : f.dst ≤ B := by rw [mask] at bit; exact bit
  by_cases a : d.mask (d.dir n).player = true
  · rw [if_pos a]
    have p : b*(d.dir n).radix ≤ B := by omega
    refine ⟨8,by decide,f,join (m := 4) front (.step rfl ⟨Nat.zero_le _,small⟩ ?_)⟩
    change Path A B ⟨if 0 < f.dst then .scale else .descend,_,_⟩ _ _
    rw [if_pos (by simp [f,a])]
    exact .step rfl ⟨hb,hr,p⟩ (.step rfl ⟨p,hi,hv⟩ (.step rfl ⟨l,one,sub⟩ (.refl _)))
  · rw [if_neg a]
    refine ⟨6,by decide,f,join (m := 2) front (.step rfl ⟨Nat.zero_le _,small⟩ ?_)⟩
    change Path A B ⟨if 0 < f.dst then .scale else .descend,_,_⟩ _ _
    rw [if_neg (by simp [f,a])]
    exact .step rfl ⟨l,one,sub⟩ (.refl _)

end ATL.Complexity.WalkBranch
