import ATL.Complexity.FlatCriterion

/-! Parse the two exact unary headers before checking the entire tree. A nonempty support implies a nonzero first header. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

open ATSPromise ATSPromise.Checked ATSRetained.Family

def payloadOf (w : Word) := Count.rest (Count.rest w)
def shape (w : Word) :=
  good w = true ∧ good (Count.rest w) = true ∧
  ∃ f : Tree (players w).val (atoms w).val, payloadOf w = tree f

def decideWord (w : Word) :=
  shape w ∧ condition (players w).val (atoms w).val (payloadOf w) (w.length+2)

theorem parse (w : Word) (s : shape w) :
    ∃ f : Tree (players w).val (atoms w).val, payloadOf w = tree f ∧
      w = encodeFormula ⟨_,_,f⟩ := by
  obtain ⟨a,b,f,e⟩ := s
  refine ⟨f,e,?_⟩
  exact (restore a).trans (congrArg (putHeader (players w).val)
    ((restore b).trans (congrArg (putHeader (atoms w).val) e)))

theorem framed (x : FormulaInput) (pos : 0 < x.players) : shape (encodeFormula x) := by
  let v := putHeader x.atoms (tree x.tree)
  have a := header ⟨x.players,pos⟩ v
  have b := header ⟨x.atoms,x.atoms_pos⟩ (tree x.tree)
  change shape (putHeader x.players v)
  dsimp only [v] at *
  rw [shape,Checked.players,Checked.atoms,payloadOf,a.1,a.2.2,a.2.1,b.1,b.2.2,b.2.1]
  exact ⟨rfl,rfl,x.tree,rfl⟩

theorem onShape (w : Word) (s : shape w) : decideWord w ↔ language w := by
  obtain ⟨f,a,b⟩ := parse w s
  have l : w.length = (players w).val+1+((atoms w).val+1+(tree f).length) := by
    exact (congrArg List.length b).trans (by simp [encodeFormula,putFormula,putHeader_length,tree,Nat.add_assoc])
  have t := criterion f (N:=w.length+2) (by omega) (by omega) (by omega)
  rw [decideWord,and_iff_right s,a,t]
  exact (onInput ⟨_,_,f⟩).symm.trans (congrArg language b.symm).to_iff

theorem decide_iff (w : Word) : decideWord w ↔ language w := by
  refine ⟨fun h => (onShape w h.1).mp h,fun h => ?_⟩
  have s : shape w := by
    obtain ⟨x,a,_,n,σ,_,e,_,A,_⟩ := h
    have d : 0 < x.players := by
      apply Classical.byContradiction
      intro b
      exact e ⟨⟨0,A.players_pos⟩,fun i => (b (Nat.zero_lt_of_lt i.isLt)).elim⟩
    have l := (decodeFormula_iff ..).mp a
    rw [l]
    exact framed x d
  exact (onShape w s).mpr h

end ATL.Complexity.FlatSAT
