import ATL.Complexity.PrefixBuilder

namespace ATL.Complexity.PrefixBuildTrace
open Encoding PrefixImage IndexMemory
open Instructions (Op)
variable {k p B : Nat}
open WordPath PathEmbedding PrefixBuilder PrefixAppend
local notation "A" => machine k p

def strategic (os : List (Op k p)) := (os.filterMap mask).length

def cost (os : List (Op k p)) := 5*os.length+(4*k+2)*strategic os+1

theorem single (b : Image) (o : Op k p) (os : List (Op k p))
    (l : b.size+(o :: os).length ≤ B) (kb : k ≤ B) (pB : p ≤ B) (t : 5 ≤ B) :
    Path A B (.next b (o :: os)) (5+(4*k+2)*(mask o).toList.length)
      (.next (PrefixStore.push b o) os) := by
  have sm : b.size < B := by rw [List.length_cons] at l; omega
  have h := liftPath (store b o os sm) (PrefixStore.path b o sm pB t)
  let r := PrefixStore.record (PrefixStore.finish b o) b.masks
  have e : r.size = b.size+1 := rfl
  unfold PrefixStore.push
  cases eq : mask o with
  | none =>
    refine .step rfl ⟨l,kb,pB,t⟩ (join (m := 1) h (.step rfl ⟨sm,by intro u; contradiction⟩ ?_))
    simp only [machine,tick,PrefixStore.cpu,WordISA.machine,PrefixStore.finish,
      PrefixStore.code,if_true,eq]
    exact .refl _
  | some c =>
    obtain ⟨u,v⟩ := MaskWords.full c (b.masks b.size) kb
    have z := liftPath (copy r os (by omega) (by omega : r.size ≤ B)) v
    rw [show 5+(4*k+2)*(some c).toList.length = 3+(4*k+1+1+1)+1 by simp; omega]
    refine .step rfl ⟨l,kb,pB,t⟩ (join h (.step rfl ⟨sm,by intro u; contradiction⟩ ?_))
    simp only [machine,tick,PrefixStore.cpu,WordISA.machine,PrefixStore.finish,
      PrefixStore.code,if_true,eq]
    exact join (m := 1) z (.step rfl ⟨by omega,by omega,by intro a; contradiction⟩ (.refl _))

theorem path (b : Image) (os : List (Op k p))
    (l : b.size+os.length ≤ B) (kb : k ≤ B) (pB : p ≤ B) (t : 5 ≤ B) :
    Path A B (.next b os) (cost os) (.done (emit b os)) := by
  induction os generalizing b with
  | nil => exact .step rfl ⟨l,kb,pB,t⟩ (.refl _)
  | cons o os ih =>
    have e : cost (o :: os) = 5+(4*k+2)*(mask o).toList.length+cost os := by
      unfold cost strategic
      rw [List.length_cons,List.filterMap_cons]
      cases mask o <;> simp [Nat.mul_add] <;> omega
    rw [e]
    exact join (single b o os l kb pB t) (ih _ (by
      rw [PrefixStore.size]; rw [List.length_cons] at l; omega))

end ATL.Complexity.PrefixBuildTrace
