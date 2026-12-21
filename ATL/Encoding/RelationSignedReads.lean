import ATL.Encoding.RelationSigned
import ATL.Encoding.RelationLength

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


variable (X : Board k p q) (Y : Board k p r) (m n : Fin k.val → Bool)

theorem mass_same (s : Fin q) :
    RelationCheck.mass ((table X n).menu s) = RelationCheck.mass ((table X m).menu s) := by
  simp only [table,Table.menu,prepare,Vector.getElem_ofFn]
  exact (proposal_mass (source X).target.game n s).trans
    (proposal_mass (source X).target.game m s).symm

theorem cost_same (d : Nat) (s : Fin q) (t : Fin r) :
    (cell (signed X Y m n d) s t).reads = (cell (signed X Y m m d) s t).reads := by
  induction d with
  | zero => simp only [signed,Signed.rounds]
  | succ d ih =>
    unfold signed at *
    rw [Signed.rounds,Signed.rounds,at_tabulate,at_tabulate]
    simp only [Signed.check,RelationCheck.reads,ih,mass_same X m n,mass_same Y m n]

theorem signed_reads :
    total (signed X Y m n (q*r)) = q*r*2*(count X*count Y) := by
  have e : total (signed X Y m n (q*r)) = total (signed X Y m m (q*r)) := by
    unfold total
    simp only [cost_same X Y m n]
  rw [e,signed,Signed.same]
  exact reads X Y m true

theorem signed_bound (z : Instance) :
    total (signed (lhs z) (rhs z) (selected z) (fun a => !(selected z a))
      (z.left.states.val*z.states.val)) ≤ 2*(pair.bits z).length^(2*z.left.players.val+4) := by
  have h := probe_bound z true
  rw [probes,reads] at h
  rw [signed_reads]
  exact h

end ATL.Encoding.Listed.Relation
