import ATL.Complexity.EndpointSchedule

/-! Read each dense menu from right to left, appending active entries
into reserved per-row storage. Sum stored successor lengths at row exit.
An array in a register denotes its handle, with separate logical size. -/
namespace ATL.Complexity.DenseMachine
open Encoding ActiveMenus SharedTable WordPath DirectoryScan
variable {k q p : Nat}

structure Acc where
  rows : Array (Array Entry)
  m : Nat

inductive Reg (q : Nat) where
  | load (a : Acc)
  | digit (s : Fin q) (n : Nat) (v : Array Entry) (a : Acc)
  | done (a : Acc)

variable (d : Dense k q p)
def add (v : Array Entry) : Option Entry → Array Entry
  | none => v
  | some e => v.push e

def tick : Reg q → Reg q
  | .load a =>
    if h : a.rows.size < q then
      .digit ⟨a.rows.size,h⟩ k (Array.emptyWithCapacity k) a
    else .done a
  | .digit s 0 v a => .load ⟨a.rows.push v,a.m+d.targets[s.val].size⟩
  | .digit s (n+1) v a =>
    if h : n < k then .digit s n (add v (keep n d.menus[s.val][n])) a else .done a
  | z => z

def legal (B : Nat) : Reg q → Prop
  | .load a => a.rows.size ≤ q ∧ q ≤ B ∧ k ≤ B ∧ a.m ≤ B
  | .digit s 0 v a => a.rows.size < q ∧ q ≤ B ∧ v.size ≤ k ∧ k ≤ B ∧
      a.m+d.targets[s.val].size ≤ B
  | .digit s (n+1) v _ => n+1 ≤ k ∧ k ≤ B ∧ q ≤ B ∧ v.size < k ∧
      ∀ h : n < k, (d.menus[s.val][n]'h).val ≤ B
  | _ => False

def machine : Machine (Reg q) := ⟨tick d,legal d,fun r =>
  match r with
  | .done _ => true
  | _ => false⟩

def row (s : Fin q) := (scan d.menus[s.val]).reverse.toArray

variable {B : Nat} (s : Fin q) (a : Acc)

theorem digits (kb : k ≤ B) (qb : q ≤ B) (r : ∀ i : Fin k, d.menus[s.val][i.val].val ≤ B)
    (l : List (Fin k)) (v : Array Entry) (cap : v.size+l.length ≤ k)
    (ord : ∀ j (h : j < l.length), l[j].val+j+1 = l.length) :
    Path (machine d) B (.digit s l.length v a) l.length
      (.digit s 0 (v.toList ++ l.filterMap fun i => keep i.val d.menus[s.val][i.val]).toArray a) := by
  induction l generalizing v with
  | nil => simp; exact .refl _
  | cons i l ih =>
    have e : i.val = l.length := by have := ord 0 (by simp); simp at this; exact this
    have hi : l.length < k := by omega
    rw [List.length_cons] at cap ⊢
    refine .step rfl ⟨by omega,kb,qb,by omega,fun h => r ⟨_,h⟩⟩ ?_
    let u := add v (keep i.val d.menus[s.val][i.val])
    have hv : u.size+l.length ≤ k := by
      unfold u
      cases keep i.val d.menus[s.val][i.val] <;> simp only [add,Array.size_push] <;> omega
    have t := ih u hv (by
      intro j h
      have f := ord (j+1) (by simp [h])
      rw [List.getElem_cons_succ,List.length_cons] at f
      omega)
    simp only [machine,tick,dif_pos hi,List.filterMap_cons]
    have e2 : keep l.length d.menus[s.val][l.length] = keep i.val d.menus[s.val][i.val] := by simp [e]
    rw [e2]
    unfold u at t
    cases z : keep i.val d.menus[s.val][i.val] <;>
      simp only [z,add,Array.toList_push,List.append_assoc,List.singleton_append] at t ⊢ <;> exact t

end ATL.Complexity.DenseMachine
