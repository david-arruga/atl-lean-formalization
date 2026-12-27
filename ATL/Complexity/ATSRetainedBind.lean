import ATL.Complexity.ATSRetainedProduct

/-! Composition for intermediate banks with polynomial path bounds.
The new producer's command table is independent of every input size. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSOracleTape.Setup
variable {J R I L : Type} {s k j e : Nat}

theorem Generates.bind [Listing R] [Listing I]
    {x : Word → Stacks J Bool} {z : Word → Stacks L Bool}
    (h : Generates s k j x) (P : Program R I Bool)
    (link : I → Option J) (out : L → Option I)
    (path : ∀ w : Word, ∃ t,
      P.Path (P.enter link (x w)) ((w.length+2)^e) t ∧
        P.answer t.control = some true ∧ Program.route out [] t.stacks = z w) :
    Generates s k j z := by
  obtain ⟨Q,K,lq,lk,G,initial,ports,d,g⟩ := h.route link
  refine ⟨Q ⊕ R,K ⊕ I,inferInstance,inferInstance,G.join P (fun _ => true) ports,
    Program.mirror ports none initial,fun i => (out i).map .inr,max d e+2,fun w => ?_⟩
  obtain ⟨y,a,yes,hb⟩ := g w
  obtain ⟨t,tail,ok,eq⟩ := path w
  dsimp only at hb
  unfold Program.enter at tail
  rw [← hb] at tail
  have b := G.join_continue P (fun _ => true) ports a yes rfl tail
  refine ⟨Program.after Q y.stacks t,?_,ok,?_⟩
  · unfold entry
    rw [Program.enter_before G initial _ P (fun _ => true) ports _ rfl]
    exact b.mono (feed_bound w.length d e)
  · rw [← eq]
    funext i
    simp only [Program.route]
    cases out i <;> rfl

def idle : Program Bool Axis Bool where
  start := true
  answer := some
  instruction q _ := (q,fun _ => .stay)
  input _ := none

theorem setup (s k j : Nat) :
    Generates s k j (fun w => values w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j)) := by
  refine ⟨_,_,inferInstance,inferInstance,idle,some,some,0,fun w => ?_⟩
  refine ⟨_,⟨0,Nat.zero_le _,rfl⟩,rfl,?_⟩
  funext i
  simp [Program.route,Program.runFrom,entry,Program.enter]

end ATL.Complexity.ATSRetained
