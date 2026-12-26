import ATL.Complexity.ATSDecision
import ATL.Complexity.ATSServiceReplay

/-! MC-011. Local correctness: answer only the SAT words actually
issued, including the first validation batch. Agreement elsewhere
is unnecessary even for the cost and query-sequence conclusions. -/
namespace ATL.Complexity.ATSCheck
open Encoding ATSOracle ATSService ATSValidity
variable (a b : Oracle) (x : Source)

theorem split_queries :
    queries a x =
      ((requests x (service a x)).toList.map fun e => (image x e).out) ++
      if (validation a x).out then ATSService.queries a x else [] := by
  rw [queries,log,List.map_append]
  split <;> rfl

theorem same_first (h : ∀ w ∈ queries a x, a w = b w) :
    requests x (service a x) = requests x (service b x) := by
  rw [split_queries] at h
  apply Vector.ext
  intro i hi
  let e := (requests x (service a x))[i]
  have m : e ∈ (requests x (service a x)).toList := List.getElem_mem
    (n := i) (by simpa using hi)
  have p := h _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,m,rfl⟩))
  simp only [image,e,requests,events,Vector.getElem_ofFn] at p
  simp only [requests,events,Vector.getElem_ofFn]
  exact congrArg (fun t => Event.mk _ _ _ (t,_)) p

theorem same_validation (h : ∀ w ∈ queries a x, a w = b w) :
    validation a x = validation b x := by
  simp only [validation,validate,inhabited,same_first a b x h]

theorem replay (h : ∀ w ∈ queries a x, a w = b w) :
    accept a x = accept b x ∧ work a x = work b x ∧ queries a x = queries b x := by
  have v := same_validation a b x h
  have e := same_first a b x h
  rw [split_queries] at h
  rw [split_queries,split_queries b]
  unfold accept work
  rw [← v,← e]
  split
  · rename_i ok
    rw [if_pos ok] at h
    obtain ⟨q,f,g⟩ := ATSService.replay_result a b x (fun u m =>
      h _ (List.mem_append_right _ m))
    rw [q,f,g]
    exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

end ATL.Complexity.ATSCheck
