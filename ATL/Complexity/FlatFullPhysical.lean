import ATL.Complexity.FlatAllTests

/-! Polynomial verification on the raw prefixed packet, with a square third block. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

open ATSPromise ATSPromise.Checked ATSRetained.Family

structure Packet where
  word : Word
  root : Word
  votes : Word
  child : Word
  firstSize : root.length = word.length+2
  secondSize : votes.length = (word.length+2)^3
  thirdSize : child.length = (word.length+2)^2

def raw (i : Packet) := ATSVerifier.prefixOf i.word ++ (i.root ++ i.votes ++ i.child)
def ctx := rawWords raw

theorem ports : Emit ctx Packet.word ∧ Emit ctx Packet.root ∧ Emit ctx Packet.votes ∧ Emit ctx Packet.child := by
  have t : Emit ctx raw := input ctx (some ())
  unfold raw at t
  simp only [ATSVerifier.prefix_pair,List.append_assoc] at t
  obtain ⟨n,d⟩ := Header.read t
  obtain ⟨w,e⟩ := ATSCell.separate n d
  have l := plus n (constant ctx 2)
  have u : Num ctx (fun i => i.root.length) := by simpa only [Packet.firstSize] using l
  have v : Num ctx (fun i => i.votes.length) := by
    simpa only [Packet.secondSize,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using product (product l l) l
  obtain ⟨x,g⟩ := ATSCell.separate u e
  exact ⟨w,x,ATSCell.separate v g⟩

variable (R : Bool)

def verify (w x y z : Word) :=
  shape w ∧ accept R (players w).val (atoms w).val (w.length+2) (payloadOf w) x y z

theorem physical : Test ctx (fun i => verify R i.word i.root i.votes i.child) := by
  obtain ⟨w,x,y,z⟩ := ports
  obtain ⟨a,k,t⟩ := dimension w
  obtain ⟨b,p,g⟩ := dimension t
  have pos := fun i : Packet => (atoms i.word).property
  exact ((Test.bit a).both ((Test.bit b).both (Syntax.tree k p pos g))).both
    (acceptTest R k p pos (plus (size w) (constant ctx 2)) g x y z)

end ATL.Complexity.FlatSAT.Temporal
