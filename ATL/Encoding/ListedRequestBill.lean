import ATL.Encoding.ListedRequestCount

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

open Directory

def validLog (x : Frame) (rs : Log) :=
  ∀ r ∈ rs, r.1 < x.states.val ∧ r.2 < x.players.val

theorem sweep_valid (x : Frame) (i : Fin x.states.val) :
    validLog x (sweep x.players.val i.val) := by
  intro r h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact ⟨i.isLt,j.isLt⟩

theorem repeat_valid (x : Frame) (rs : Log) (h : validLog x rs) (n : Nat) :
    validLog x (repeatLog rs n) := by
  induction n with
  | zero => simp [validLog,repeatLog]
  | succ n ih =>
    intro r hr
    rw [repeatLog,List.mem_append] at hr
    exact hr.elim (h r) (ih r)

theorem requests_valid (mode : Mode) (x : Frame) : validLog x (requests mode x) := by
  intro r h
  simp only [requests,rows_eq,List.flatMap_map,List.mem_flatMap] at h
  obtain ⟨i,_,he⟩ := h
  cases mode with
  | buffered => exact sweep_valid x i r he
  | direct =>
    simp only [outer,directLog,List.mem_cons] at he
    rcases he with e|e
    · subst r; exact ⟨i.isLt,x.players.property⟩
    · exact repeat_valid x _ (sweep_valid x i) _ r e

def unitCost (x : Frame) := 2*Directory.bits (x.states.val*(x.players.val+1))+2

def cost (x : Frame) (rs : Log) :=
  bill (layout (Directory.labels x) (menus x)) rs

theorem cost_exact (x : Frame) (rs : Log) (h : validLog x rs) :
    cost x rs = rs.length * unitCost x := by
  unfold cost bill
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨i,j⟩ := r
    obtain ⟨hi,hj⟩ := h _ List.mem_cons_self
    have tail : validLog x rs := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [List.map_cons,List.sum_cons,ih tail,List.length_cons,Nat.succ_mul,Nat.add_comm]
    dsimp only
    rw [access_ok (Directory.labels x) (menus x) ⟨i,hi⟩ ⟨j,hj⟩]
    rfl

theorem direct_bill (x : Frame) :
    cost x (requests .direct x) = full x * unitCost x := by
  rw [cost_exact _ _ (requests_valid _ _),direct_count]

theorem buffered_bill (x : Frame) :
    cost x (requests .buffered x) = once x * unitCost x := by
  rw [cost_exact _ _ (requests_valid _ _),buffered_count]

theorem strictly_less (x : Frame) :
    cost x (requests .buffered x) < cost x (requests .direct x) := by
  rw [cost_exact _ _ (requests_valid _ _),cost_exact _ _ (requests_valid _ _),saved]
  exact Nat.mul_lt_mul_of_pos_right (by have := x.states.property; omega) (by unfold unitCost; omega)

end ATL.Encoding.Listed.Wire.Pull.Schedule
