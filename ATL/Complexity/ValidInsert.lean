import ATL.Complexity.ValidHeader

/-! Insert one bit by carrying the displaced symbol to the end of the
word, then return to the first cell using the blank at position −1. -/
namespace ATL.Complexity.ValidInsert
open Encoding TickPath DecisionLink TapeView TapeSweep TapeShift
variable {a : Nat}

def hold (b : Bool) : Fin 4 := if b then 1 else 0

def insert (a : Nat) (b : Bool) : Machine 4 a where
  start := hold b
  answer p := if p == 3 then some true else none
  transition p x :=
    if p == 2 then match x with
      | .input _ => ⟨2,x,.left⟩
      | _ => ⟨3,x,.right⟩
    else match x with
      | .input y => ⟨hold y,.input (p == 1),.right⟩
      | _ => ⟨2,.input (p == 1),.stay⟩

theorem carry (b : Bool) (w : Word) (l : Cells a) (z : Bool) :
    Path (insert a b) (view (hold z) l (raw a w ++ [.blank])) (w.length+1)
      (prev 2 ((raw a (z :: w)).reverse ++ l) []) := by
  induction w generalizing l z with
  | nil =>
    cases z <;> exact stay _ [] rfl rfl
  | cons x w ih =>
    have t : Path (insert a b) (view (hold z) l (raw a (x :: w) ++ [.blank])) 1
        (view (hold x) (.input z :: l) (raw a w ++ [.blank])) := by
      cases z <;> exact right _ _ rfl rfl
    have q := join t (ih (.input z :: l) x)
    rw [List.length_cons,Nat.add_comm 1] at *
    simpa [raw,List.reverse_cons,List.append_assoc] using q

theorem run (a : Nat) (b : Bool) (u w : Word) :
    Call (insert a b) u.length (Machine.initialTape (u ++ w))
      (w.length+1+(u ++ b :: w).length+1) true 0 (Machine.initialTape (u ++ b :: w)) := by
  let v := u ++ b :: w
  have t := carry b w ((raw a u).reverse ++ [.blank]) b
  have eq : (raw a (b :: w)).reverse ++ ((raw a u).reverse ++ [.blank]) =
      v.reverse.map Symbol.input ++ [.blank] := by simp [v,raw]
  rw [eq] at t
  have q := TapeSweep.reverse v.reverse Symbol.input Symbol.input (l := [.blank])
    [] (by simp) (M := insert a b) (p := 2) rfl (by intro; rfl)
  rw [List.reverse_reverse,List.length_reverse,List.append_nil] at q
  have last : Path (insert a b) (view 2 [] (.blank :: raw a v)) 1
      (view 3 [.blank] (raw a v)) := right _ _ rfl rfl
  have path := translate 1 (join (join t q) last)
  have out : shift 1 (view (3 : Fin 4) [.blank] (raw a v)) =
      ⟨3,0,Machine.initialTape v⟩ := by
    simp only [shift,view,List.reverse_singleton,List.singleton_append,List.length_singleton]
    congr 1
    funext j
    simp only [tape,Machine.initialTape]
    by_cases h : j < 0
    · rw [if_pos h]
      split
      · rfl
      · rw [show (j+1).toNat = 0 by omega]; rfl
    · rw [if_neg h,if_neg (by omega),show (j+1).toNat = j.toNat+1 by omega]
      simp only [List.getElem?_cons_succ,raw,List.getElem?_map]
      cases v[j.toNat]? <;> rfl
  rw [cursor,out] at path
  exact ⟨3,path,rfl⟩

end ATL.Complexity.ValidInsert
