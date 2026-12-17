import ATL.Complexity.SATRegisterFind

/-! Translate search results into indexed next requests. The first
out-of-range value fits strictly inside the input. -/
namespace ATL.Complexity.SATRegisterAddress
open Encoding SATCanvas SATRegisterEqual SATRegisterFind SATSlotSite SATSlotCoverage
open SATRankOrder DecisionLink TypeElimination.Voting

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)

theorem capacity : (slots x.tree).length < B := by
  rw [← SATRankIndex.total,SATRankPrefix.count x B _ (SATMarks.pending x)]
  have l := List.length_filter_le (hit x) (SATIndex.positions x).reverse
  rw [SATMarks.size] at l
  have n := nodes_le_payload x.tree (indexWidth x.atoms)
  rw [encodeFormula_length]; omega

structure Address (j : Index x) (i : Nat) (g : Bool) : Prop where
  inside : i < B
  enabled : active x i g = true
  key : word x i g = request x j

theorem found (j : Index x) :
    ∃ t ≤ cost B, ∃ i g, Address x j i g ∧
      Call locate (-3) (input x a b j.val) t true i (input x a b j.val) := by
  obtain ⟨t,ht,l,p,h⟩ := SATRegisterFind.call x a b j.val
  have lt : j.val < rank x B := by rw [SATRankIndex.total]; exact j.isLt
  rw [Post,if_pos lt] at h
  rw [decide_eq_true lt] at p
  obtain ⟨i,rfl,hi,yes,r⟩ := h
  have one (g : Bool) (e : active x i g = true) : Address x j i g := by
    obtain ⟨k,eq⟩ := present x i g e
    have same : k = j := Fin.ext ((SATRankIndex.index x i g e k eq).symm.trans r)
    exact ⟨hi,e,same ▸ eq⟩
  rcases Bool.or_eq_true_iff.mp yes with e|e <;> exact ⟨t,ht,i,_,one _ e,p⟩

theorem absent (k : Nat) (ge : (slots x.tree).length ≤ k) :
    ∃ t ≤ cost B, Call locate (-3) (input x a b k) t false (-3) (input x a b k) := by
  obtain ⟨t,ht,l,p,h⟩ := SATRegisterFind.call x a b k
  have no : ¬ k < rank x B := by rw [SATRankIndex.total]; omega
  rw [Post,if_neg no] at h
  rw [h,decide_eq_false no] at p
  exact ⟨t,ht,p⟩

theorem owner {j : Index x} {i : Nat} {g : Bool} (h : Address x j i g) :
    SATVirtual.mask x.players (SATVirtual.source x i) = (ownerOf x.tree j).toList := by
  obtain ⟨c,f,e,m,_⟩ := site x i g h.enabled
  have eq := e.symm.trans h.key
  simp only [request,SATVoteSlots.code,SATIntervals.payload_inj,InputFormula.next.injEq] at eq
  rw [m,eq.1]; rfl

end ATL.Complexity.SATRegisterAddress
