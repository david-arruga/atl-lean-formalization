import ATL.Complexity.SATSlotSite

/-! Connect the physical flags to the original slot indices. -/
namespace ATL.Complexity.SATSlotCoverage
open Encoding SATSlotSite SATVirtual SATIntervals SATVoteSlots TypeElimination.Voting

variable (x : FormulaInput)
abbrev Index (x : FormulaInput) := Fin (slots x.tree).length
def request (j : Index x) := code (slots x.tree)[j.val]

theorem present (i : Nat) (g : Bool) (h : active x i g = true) :
    ∃ j : Index x, word x i g = request x j := by
  obtain ⟨c,f,e,_⟩ := site x i g h
  have r := (retained x i _).mp (Bool.and_eq_true_iff.mp h).1
  have hit : word x i g ∈ (SATRetain.representatives x).map (key x) :=
    List.mem_map.mpr ⟨_,r,rfl⟩
  rw [SATRetain.ordered,e,SATVoteMatch.member,← mem_slots] at hit
  obtain ⟨j,lt,v⟩ := List.getElem_of_mem hit
  exact ⟨⟨j,lt⟩,by simp only [request,v,e]; rfl⟩

theorem cover (j : Index x) :
    ∃ i ∈ SATIndex.positions x, ∃ g, active x i g = true ∧ word x i g = request x j := by
  have h := List.getElem_mem (l := slots x.tree) j.isLt
  have mem := (mem_slots x.tree (slots x.tree)[j.val].1 (slots x.tree)[j.val].2).mp h
  have hit : request x j ∈ (SATRetain.representatives x).map (key x) := by
    rw [SATRetain.ordered,request,code,SATVoteMatch.member]
    exact mem
  obtain ⟨⟨i,k⟩,r,e⟩ := List.mem_map.mp hit
  have m := (SATVirtual.member ((SATRetain.stable x _).subset r)).1
  have flag := (retained x i k).mpr r
  have t : (key x ⟨i,k⟩).take 3 = nextTag := by rw [e]; rfl
  refine ⟨i,m,?_⟩
  cases k with
  | plain => exact ⟨false,by simp [active,kind,flag,show (source x i).take 3 = nextTag from t],e⟩
  | step => exact ⟨true,by simp [active,kind,flag],e⟩
  | negative | negStep => simp [key,render,notTag,nextTag] at t

theorem unique (j k : Index x) (h : request x j = request x k) : j = k := by
  simp only [request,code,payload_inj,InputFormula.next.injEq] at h
  have eq := Prod.ext h.1 h.2
  have nd := List.pairwise_iff_getElem.mp (slots_size x.tree).1
  apply Fin.ext
  by_cases a : j.val < k.val
  · exact (nd _ _ j.isLt k.isLt a eq).elim
  by_cases b : k.val < j.val
  · exact (nd _ _ k.isLt j.isLt b eq.symm).elim
  omega

end ATL.Complexity.SATSlotCoverage
