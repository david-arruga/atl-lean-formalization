import ATL.Complexity.FlatFullBackward

/-! Total word problem for the two grammars. Malformed words, nested modalities and zero support are rejected. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)

open ATSPromise Checked

def language (w : Word) :=
  ∃ x, decodeFormula w = some x ∧ flat R x.tree ∧ tight R x.tree

theorem onInput (x : FormulaInput) :
    language R (encodeFormula x) ↔ flat R x.tree ∧ tight R x.tree := by
  simp [language]

def decideWord (w : Word) :=
  shape w ∧ condition R (players w).val (atoms w).val (payloadOf w) (w.length+2)

theorem criterion (f : Tree k p) (l : k+1 ≤ N) (room : p+(tree f).length < N)
    (d : 2 ≤ N) :
    condition R k p (tree f) N ↔ flat R f ∧ tight R f := by
  have fit : base (tree f)+base (tree f) ≤ N*N := by
    rw [← Nat.two_mul]
    exact Nat.mul_le_mul d (by unfold base; omega)
  refine ⟨backward R d l fit,fun ⟨a,b⟩ => forward R a room ?_ b⟩
  have := nodes_le_payload f (indexWidth p)
  rw [count]
  simp only [tree,putTree_length,List.length_nil] at room
  omega

theorem onShape (w : Word) (s : shape w) : decideWord R w ↔ language R w := by
  obtain ⟨f,a,b⟩ := parse w s
  have l : w.length = (players w).val+1+((atoms w).val+1+(tree f).length) := by
    exact (congrArg List.length b).trans (by simp [encodeFormula,putFormula,putHeader_length,tree,Nat.add_assoc])
  have t := criterion R f (N:=w.length+2) (by omega) (by omega) (by omega)
  rw [decideWord,and_iff_right s,a,t]
  exact (onInput R ⟨_,_,f⟩).symm.trans (congrArg (language R) b.symm).to_iff

theorem decide_iff (w : Word) : decideWord R w ↔ language R w := by
  refine ⟨fun h => (onShape R w h.1).mp h,fun h => ?_⟩
  have s : shape w := by
    obtain ⟨x,a,_,n,σ,pos,_,e,_⟩ := h
    have d : 0 < x.players := by
      apply Classical.byContradiction
      intro b
      exact e ⟨⟨0,pos⟩,fun i => (b (Nat.zero_lt_of_lt i.isLt)).elim⟩
    rw [(decodeFormula_iff ..).mp a]
    exact framed x d
  exact (onShape R w s).mpr h

end ATL.Complexity.FlatSAT.Temporal
