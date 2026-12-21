import ATL.Model.RelationProfiles

namespace ATL.RelationCheck
variable {q r p k : Nat}

def sum (f : Fin q → Nat) := ((List.finRange q).map f).sum

theorem scale (a : Nat) (f : Fin q → Nat) : sum (fun s => a*f s) = a*sum f := by
  unfold sum
  generalize List.finRange q = xs
  induction xs with
  | nil => simp
  | cons s xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

def volume (X : Table q p) := sum fun s => mass (X.menu s)

def total (D : Matrix q r) := sum fun s => sum fun t => (cell D s t).reads

theorem total_reads (X : Table q p) (Y : Table r p) (back : Bool) (n : Nat) :
    total (compute X Y back n) = n*directions back*(volume X*volume Y) := by
  unfold total
  simp only [pair_reads,scale]
  have g : sum (fun s => mass (X.menu s)*volume Y) = volume X*volume Y := by
    rw [Nat.mul_comm (volume X),← show sum (fun s => mass (X.menu s)) = volume X from rfl,← scale]
    exact congrArg sum (funext fun s => Nat.mul_comm _ _)
  exact congrArg (fun z => n*directions back*z) g

theorem volume_eq (G : FiniteCGS k q p) (mask : Fin k → Bool)
    (labels : ∀ s, DecidablePred (G.label s)) :
    volume (prepare G mask labels) = G.transitionCount := by
  simp [volume,Table.menu,prepare,proposal_mass,sum,FiniteCGS.transitionCount]

theorem explicit_reads (G : FiniteCGS k q p) (H : FiniteCGS k r p) (mask : Fin k → Bool)
    (a : ∀ s, DecidablePred (G.label s)) (b : ∀ t, DecidablePred (H.label t)) (back : Bool) :
    total (compute (prepare G mask a) (prepare H mask b) back (q*r)) =
      q*r*directions back*(G.transitionCount*H.transitionCount) := by
  rw [total_reads,volume_eq,volume_eq]

end ATL.RelationCheck
