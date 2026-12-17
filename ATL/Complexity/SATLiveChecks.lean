import ATL.Complexity.SATPruneBound

/-! Separate one-step and eventuality obligations on the same live
row. The second test is required only after the first succeeds. -/
namespace ATL.Complexity.SATLiveChecks
open Encoding SATCanvas SATLive SATChoices SATScatter SATBankTape SATTableCounter
open SATQueryLogic SATIntervals TypeElimination DecisionLink DecisionSeq

variable (x : FormulaInput) (v u w : Word) (i : Fin (rows x v).length)

structure Current : Prop where
  live : v[u.length]? = some true
  mask : (masks (dim x))[u.length]? = some w
  index : i.val = rank v u.length

theorem membership (h : Current x v u w i) (pos : 0 < x.players)
    (e : SATVirtual.Entry) (legal : SATQueryCell.Valid x e) :
    Tests (SATMembership.machine e.kind) e.addr (atRow x w v u)
      (decide (SATVirtual.key x e ∈ (rows x v)[i.val].map payload))
      (501*((encodeFormula x).length+5)^6) := by
  obtain ⟨j,hj,eq,_⟩ := SATLiveIndex.index x v h.live h.mask
  have same : i = j := Fin.ext (h.index.trans hj.symm)
  rw [same,eq]
  exact SATMembership.complete (SATSnapshot.bank v u) w (width (List.mem_of_getElem? h.mask)) pos legal

def next := Voting.survivesNext x.tree (rows x v)[i.val] (rows x v)
def witnesses := ∀ e : Voting.Eventuality x.players x.atoms,
  e.claim ∈ (rows x v)[i.val] → Voting.Eventuality.hasWitness x.tree e (rows x v) i = true

variable {m n : Nat} (M : Machine m space) (N : Machine n space)

def NextTest (cost : Nat) := ∀ u w i, Current x v u w i →
  ∃ t ≤ cost, Call M (-3) (atRow x w v u) t (next x v i) (-3) (atRow x w v u)

def WitnessTest (cost : Nat) := ∀ u w i, Current x v u w i → next x v i = true →
  ∃ t ≤ cost, ∃ b, Call N (-3) (atRow x w v u) t b (-3) (atRow x w v u) ∧
    (b = true ↔ witnesses x v i)

theorem combine {c d : Nat} (one : NextTest x v M c) (many : WitnessTest x v N d) :
    SATLiveIndex.RowTest x v (follow M N) (c+d) := by
  intro u w i live mask rank
  have h : Current x v u w i := ⟨live,mask,rank⟩
  obtain ⟨_,le,a⟩ := one _ _ _ h
  have eq : passes x.tree (rows x v) i = true ↔ next x v i = true ∧ witnesses x v i :=
    passes_iff ..
  cases b : next x v i <;> rw [b] at a eq
  · rw [show passes x.tree (rows x v) i = false by simp at eq; exact eq]
    exact ⟨_,by omega,fail N a⟩
  · obtain ⟨_,lt,y,p,ok⟩ := many _ _ _ h b
    rw [show passes x.tree (rows x v) i = y by
      apply Bool.eq_iff_iff.mpr; rw [eq,ok]; simp]
    exact ⟨_,Nat.add_le_add le lt,pass a p⟩

end ATL.Complexity.SATLiveChecks
