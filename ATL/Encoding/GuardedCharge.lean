import ATL.Encoding.GuardedCube
import ATL.Encoding.GuardedBatch

/-! A destination that identifies its entire input bit vector forces
a distinct first matching position for every vertex. Charge each
outgoing edge to an occurrence in that position's guard. -/
namespace ATL.Encoding.Guarded.Cube
open Compression
variable {k q : Nat}

def first (j : Fin k → Nat) (i : Nat) : Rules k q → Nat
  | [] => i
  | (g,_) :: xs => if g.eval j then i else first j (i+1) xs

theorem lower (j : Fin k → Nat) (i : Nat) (xs : Rules k q) :
    i ≤ first j i xs := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    rw [first]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih _)

theorem same_hit (j l : Fin k → Nat) (d : Fin q) (i : Nat) (xs : Rules k q)
    (e : first j i xs = first l i xs) : choose j d xs = choose l d xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons z xs ih =>
    have := lower j (i+1) xs
    have := lower l (i+1) xs
    simp only [first,choose] at e ⊢
    by_cases h : z.1.eval j = true <;> by_cases b : z.1.eval l = true <;>
      simp [h,b] at e ⊢
    · omega
    · omega
    · exact ih _ e

/-- Bill the guard at the specified position only. The unconditional
default cannot have a later neighbor and carries zero edge charge. -/
def fee (i n : Nat) : Rules k q → Nat
  | [] => 0
  | (g,_) :: xs => (if n = i then g.size else 0) + fee (i+1) n xs

theorem once (i c : Nat) (ns : List Nat) (h : ns.Nodup) :
    (ns.map fun n => if n = i then c else 0).sum ≤ c := by
  induction ns with
  | nil => exact Nat.zero_le _
  | cons n ns ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons]
    by_cases e : n = i
    · subst n
      have m : (ns.map fun n => if n = i then c else 0) = ns.map (fun _ => 0) := by
        apply List.map_congr_left
        intro a ha
        exact if_neg (by intro eq; exact u (eq ▸ ha))
      simp [m,List.map_const',List.sum_replicate_nat]
    · simpa only [if_neg e,Nat.zero_add] using ih v

theorem fees (ns : List Nat) (h : ns.Nodup) (i : Nat) (xs : Rules k q) :
    (ns.map fun n => fee i n xs).sum ≤ (xs.map fun z => z.1.size).sum := by
  induction xs generalizing i with
  | nil => simp [fee,List.map_const',List.sum_replicate_nat]
  | cons z xs ih =>
    simp only [fee,List.map_cons,List.sum_cons]
    rw [split_sum]
    exact Nat.add_le_add (once _ _ _ h) (ih _)

variable (f : Fin k → Bool → Nat)

def point (u : Fin k → Bool) : Fin k → Nat := fun a => f a (u a)

theorem separated (u : Fin k → Bool) (a : Fin k) (g : Guard k)
    (t : g.eval (point f u) = true) (b : g.eval (point f (flip a u)) = false) :
    1 ≤ (literals a g).length := by
  cases h : literals a g with
  | nil =>
    have e := eval_eq g (point f u) (point f (flip a u)) (by
      intro i v hv
      by_cases eq : i = a
      · subst i; simp [h] at hv
      · simp [point,flip,eq])
    simp [t,b] at e
  | cons v xs => simp

def order (i : Nat) (xs : Rules k q) (u : Fin k → Bool) :=
  first (point f u) i xs

theorem outgoing (i : Nat) (xs : Rules k q) (u : Fin k → Bool) :
    sum (rising (order f i xs) u) ≤ fee i (order f i xs u) xs := by
  induction xs generalizing i with
  | nil =>
    have z : rising (order f i ([] : Rules k q)) u = fun _ => 0 := by
      funext a
      simp [rising,order,first]
    simp [z,sum,fee,List.map_const',List.sum_replicate_nat]
  | cons z xs ih =>
    obtain ⟨g,t⟩ := z
    by_cases e : g.eval (point f u) = true
    · have h (a : Fin k) : rising (order f i ((g,t)::xs)) u a ≤ (literals a g).length := by
        unfold rising
        split
        · rename_i edge
          apply separated f u a g e
          cases b : g.eval (point f (flip a u))
          · rfl
          · simp [order,first,e,b] at edge
        · exact Nat.zero_le _
      have v := Nat.le_trans (GameBounds.sum_mono (List.finRange k) _ _ h) (literals_le g)
      apply Nat.le_trans v
      simp [fee,order,first,e]
    · have h (a : Fin k) : rising (order f i ((g,t)::xs)) u a ≤
          rising (order f (i+1) xs) u a := by
        have := lower (point f u) (i+1) xs
        by_cases b : g.eval (point f (flip a u)) = true
        · simp only [rising,order,first,if_neg e,if_pos b]
          rw [if_neg (by omega)]
          exact Nat.zero_le _
        · simp only [rising,order,first,if_neg e,if_neg b]; exact Nat.le_refl _
      apply Nat.le_trans (GameBounds.sum_mono (List.finRange k) _ _ h)
      apply Nat.le_trans (ih (i+1))
      simp only [fee,order,first,if_neg e]
      exact Nat.le_add_left ..

end ATL.Encoding.Guarded.Cube
