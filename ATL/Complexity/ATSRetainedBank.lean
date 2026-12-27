import ATL.Complexity.ATSPrintIndexJoin
import ATL.Complexity.ATSReplaySetupTransfer

/-! A producer starts with the word and the three setup dimensions.
Its output ports must simultaneously realize a prescribed bank.
The printer sees each live port from the beginning. No transition
copies an unbounded stack. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSOracleTape.Setup
variable {J R : Type} {s k j e : Nat}

def Generates (s k j : Nat) (bank : Word → Stacks J Bool) : Prop :=
  ∃ (Q K : Type) (_ : Listing Q) (_ : Listing K) (G : Program Q K Bool)
    (initial : K → Option Axis) (ports : J → Option K) (d : Nat), ∀ w : Word, ∃ y,
      G.Path (entry G id initial w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j))
        ((w.length+2)^d) y ∧
      G.answer y.control = some true ∧ Program.route ports [] y.stacks = bank w

theorem Generates.suffix [Listing R] [Listing J] [DecidableEq J]
    {bank : Word → Stacks J Bool} {F : Recipe}
    (P : Program R J Bool) (out : J)
    (h : Generates s k j (fun w => Join.set out (bank w) []))
    (p : ∀ w : Word, Join.Push P out (bank w) (bytes s k j F w) ((w.length+2)^e)) :
    Suffix s k j F := by
  obtain ⟨Q,K,lq,lk,G,initial,ports,d,g⟩ := h
  refine ⟨Q ⊕ R,K ⊕ J,Bool,inferInstance,inferInstance,inferInstance,
    G.join P (fun _ => true) ports,id,id,Program.mirror ports none initial,
    .inr out,id,max d e+2,fun _ => rfl,?_⟩
  intro w
  obtain ⟨y,a,yes,hb⟩ := g w
  obtain ⟨q,ok,tail⟩ := p w []
  dsimp only at hb
  rw [← hb] at tail
  have t := G.join_continue P (fun _ => true) ports a yes rfl tail
  refine ⟨Program.after Q y.stacks ⟨q,Join.set out (bank w) (bytes s k j F w ++ [])⟩,true,?_,?_,?_⟩
  · unfold entry
    rw [Program.enter_before G initial _ P (fun _ => true) ports _ rfl]
    exact t.mono (feed_bound w.length d e)
  · exact ok
  · change (Join.set out _ (_ ++ []) out).map id = _
    simp [Join.set]

/-- Omission, renaming and finite fan-out of tracks require no postprocessing. -/
theorem Generates.route {bank : Word → Stacks J Bool}
    (h : Generates s k j bank) (links : R → Option J) :
    Generates s k j (fun w => Program.route links [] (bank w)) := by
  obtain ⟨Q,K,lq,lk,G,initial,ports,d,g⟩ := h
  refine ⟨Q,K,lq,lk,G,initial,fun i => (links i).bind ports,d,fun w => ?_⟩
  obtain ⟨y,a,yes,hb⟩ := g w
  refine ⟨y,a,yes,?_⟩
  dsimp only
  rw [← hb]
  funext i
  simp only [Program.route]
  cases links i <;> rfl

end ATL.Complexity.ATSRetained
