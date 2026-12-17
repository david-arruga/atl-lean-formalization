import ATL.Complexity.SATDirectionSource

/-! The generated continuation belongs to the closure even when
deduplication keeps an explicit request at a different address. -/
namespace ATL.Complexity.SATDirectionTarget
open Encoding SATSite SATSlotSite SATSlotCoverage SATVirtual SATIntervals
open SATWitnessPort TypeElimination Voting

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (l : Nat)

theorem legal (h : At x l (target x e).2) :
    SATQueryCell.Valid x ⟨l,.step⟩ ∧ word x l true = SATVoteSlots.code (target x e) := by
  refine ⟨⟨h.1,?_⟩,?_⟩
  · change Kind.step ∈ kinds (source x l)
    rw [h.word]
    cases e <;> simp [target,kinds,payload,putTree]
  · simp only [word,key,kind,if_true,h.word]
    cases e <;> simp [target,SATVoteSlots.code,render,mask,payload,putTree,nextTag]

theorem index (h : At x l (target x e).2) :
    ∃ j : Index x, (slots x.tree)[j.val] = target x e ∧ word x l true = request x j := by
  obtain ⟨valid,eq⟩ := legal x e l h
  have pos : l ∈ SATIndex.positions x := by
    obtain ⟨u,mem,t⟩ := (SATMarks.marked_iff x l).mp h.1
    rwa [show l = u by omega]
  have mem : SATVoteSlots.code (target x e) ∈ (closure x.tree).map payload := by
    rw [← SATClosure.closure_eq,← eq]
    apply List.mem_eraseDups.mpr
    exact List.mem_flatMap.mpr ⟨source x l,List.mem_map.mpr ⟨l,pos,rfl⟩,by
      rw [← SATVirtual.emit]
      exact List.mem_map.mpr ⟨_,valid.2,rfl⟩⟩
  rw [SATVoteSlots.code,SATVoteMatch.member,← mem_slots] at mem
  obtain ⟨j,lt,t⟩ := List.getElem_of_mem mem
  exact ⟨⟨j,lt⟩,t,by rw [request,eq]; exact congrArg SATVoteSlots.code t.symm⟩

end ATL.Complexity.SATDirectionTarget
