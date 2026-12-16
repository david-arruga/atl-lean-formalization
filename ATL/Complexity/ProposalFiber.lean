import ATL.Complexity.ProposalRank

/-! Every full row splits bijectively into a proposal and a reply.
Repeated successors do not identify distinct row occurrences. -/
namespace ATL.Complexity.ProposalFiber
open Encoding ProfileInverse
variable {k : Nat} (d : Menus k) (a : Fin k → Bool)

open ProposalRank
local notation "A" => radix d a
local notation "B" => radix d (fun i => !a i)

def merge (u : Joint A) (v : Joint B) : Joint d := fun i =>
  ⟨if a i then (u i).val else (v i).val,by
    have hu := (u i).isLt
    have hv := (v i).isLt
    cases e : a i <;> simp [radix,e] at hu hv ⊢ <;> assumption⟩

theorem left (u : Joint A) (v : Joint B) : project d a (merge d a u v) = u := by
  funext i
  apply Fin.ext
  have h := (u i).isLt
  cases e : a i <;> simp [project,merge,radix,e] at h ⊢
  omega

theorem right (u : Joint A) (v : Joint B) :
    project d (fun i => !a i) (merge d a u v) = v := by
  funext i
  apply Fin.ext
  have h := (v i).isLt
  cases e : a i <;> simp [project,merge,radix,e] at h ⊢
  omega

theorem join (j : Joint d) :
    merge d a (project d a j) (project d (fun i => !a i) j) = j := by
  funext i
  apply Fin.ext
  cases e : a i <;> simp [project,merge,e]

def pair (j : Joint d) : Fin (entries A) × Fin (entries B) :=
  (rank d a j,rank d (fun i => !a i) j)

def row (p : Fin (entries A) × Fin (entries B)) : Joint d :=
  merge d a (unrank _ p.1) (unrank _ p.2)

theorem split (p : Fin (entries A) × Fin (entries B)) : pair d a (row d a p) = p := by
  simp only [pair,row,rank,left,right,inverse]

theorem recover (j : Joint d) : row d a (pair d a j) = j := by
  simp only [row,pair,rank,digits,join]

def fiber (p : Fin (entries A)) := (List.finRange (entries B)).map fun v => row d a (p,v)

theorem mem (j : Joint d) (p : Fin (entries A)) :
    j ∈ fiber d a p ↔ rank d a j = p := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact congrArg Prod.fst (split d a (p,v))
  · intro h
    exact List.mem_map.mpr ⟨(pair d a j).2,List.mem_finRange _,by rw [← h]; exact recover d a j⟩

theorem distinct (p : Fin (entries A)) : (fiber d a p).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (List.nodup_finRange _)
  intro x y ne eq
  have h := congrArg (pair d a) eq
  rw [split,split] at h
  exact ne (congrArg Prod.snd h)

theorem size (p : Fin (entries A)) :
    (fiber d a p).length = entries d / count d a := by
  rw [← product d a,Nat.mul_div_cancel_left _ (show 0 < count d a from entries_pos _)]
  simp [fiber,count]

end ATL.Complexity.ProposalFiber
