import ATL.Complexity.ImplicitCriterion
import ATL.Complexity.ATSCellPorts

/-! A precise remaining machine obligation. The three ports are
constructed from one word by a fixed stack computation. Neither
the query nor either strategy requires a well-formedness proof. -/
namespace ATL.Complexity.Implicit.Upper
open Encoding ATSPromise ATSRetained.Family

structure Packet where
  word : Word
  left : Word
  right : Word
  sizeLeft : left.length = word.length+2
  sizeRight : right.length = word.length+2

def inputWord (x : Packet) := ATSVerifier.prefixOf x.word ++ (x.left ++ x.right)
def ctx := rawWords inputWord

theorem ports : Emit ctx Packet.word ∧ Emit ctx Packet.left ∧ Emit ctx Packet.right := by
  have t : Emit ctx inputWord := input ctx (some ())
  unfold inputWord at t
  simp only [ATSVerifier.prefix_pair] at t
  obtain ⟨n,d⟩ := Header.read t
  obtain ⟨w,e⟩ := ATSCell.separate n d
  have u : Num ctx (fun x => x.left.length) := by
    simpa only [Packet.sizeLeft] using plus n (constant ctx 2)
  exact ⟨w,ATSCell.separate u e⟩

def Physical := Test ctx (fun x => accepts x.word x.left x.right)

theorem sufficient (g : Physical) : InSigma2P Wire.Pre := by
  obtain ⟨V,p,t⟩ := onWords inputWord g
  refine ⟨V,1,1,p,fun w => ?_⟩
  rw [← iff_pre,decision,Nat.pow_one]
  apply exists_congr
  intro z
  apply and_congr_right
  intro l
  exact forall_congr' fun v => forall_congr' fun h => (t ⟨w,z,v,l,h⟩).symm

theorem complete_of_matrix (g : Physical) :
    InSigma2P Wire.Pre ∧ ∀ L, InSigma2P L → HardWriter.Reduces L Wire.Pre :=
  ⟨sufficient g,fun _ => Projection.preHard⟩

end ATL.Complexity.Implicit.Upper
