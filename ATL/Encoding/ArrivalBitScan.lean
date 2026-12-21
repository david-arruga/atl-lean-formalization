import ATL.Encoding.ArrivalActionBits

/-! Materialize each encoded profile once, then charge the prefix
consumed by each comparison, irrespective of its result. -/
namespace ATL.Encoding.Listed.Forward.ActionBits
open Wire.Pull.Path
variable {k u : Nat}

def size (ws : List Word) := (ws.map List.length).sum

def store (d : Menus k) := (build d).items.map pack

theorem storage (d : Menus k) : size (store d) ≤ entries d * choices d := by
  rw [store,order,size,List.map_map,List.map_map,← fullProfiles_length]
  generalize fullProfiles d = js
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (profile j)

def walk (a i : Nat) (fallback : Fin u) : Nat → List Word → List (Fin u) × Nat
  | _, [] => ([],0)
  | b, w::ws =>
    let t := inspect i a w
    let r := walk a i fallback (b+1) ws
    let j := if h : b < u then (⟨b,h⟩ : Fin u) else fallback
    (if t.1 then j::r.1 else r.1,t.2+r.2)

theorem walk_eq (a i : Nat) (fallback : Fin u) (b : Nat) (ls : List Spine) :
    (walk a i fallback b (ls.map pack)).1 = (Cache.visit a i fallback b ls).1 ∧
    (walk a i fallback b (ls.map pack)).2 ≤ size (ls.map pack) := by
  induction ls generalizing b with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons l ls ih =>
    rw [List.map_cons,walk,Cache.visit]
    simp only [(inspect_eq i a l).1,(ih (b+1)).1,true_and]
    exact Nat.add_le_add (inspect_eq i a l).2 (ih _).2

def group (d : Menus k) (fallback : Fin u) (b : Nat) (ws : List Word) (a : Fin k) :=
  (List.finRange (d a).val).map fun i => walk a.val i.val fallback b ws

def cost (d : Menus k) (fallback : Fin u) (b : Nat) :=
  ((List.finRange k).map fun a =>
    ((group d fallback b (store d) a).map Prod.snd).sum).sum

theorem charge (d : Menus k) (fallback : Fin u) (b : Nat) :
    cost d fallback b ≤ choices d * size (store d) := by
  have one (a : Fin k) :
      ((group d fallback b (store d) a).map Prod.snd).sum ≤ (d a).val * size (store d) := by
    rw [group,List.map_map]
    conv => rhs; rw [← List.length_finRange (n := (d a).val)]
    generalize List.finRange (d a).val = is
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (walk_eq _ _ _ _ _).2
  rw [cost,choices]
  generalize List.finRange k = as
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (one a) ih

end ATL.Encoding.Listed.Forward.ActionBits
