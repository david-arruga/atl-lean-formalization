import ATL.Complexity.CountLoop
import ATL.Complexity.TapeReader

/-! A physical reader for a block controlled by a positive count at the
start of the word or immediately after a positive player header. -/
namespace ATL.Complexity.CountReader
open Encoding Skip TickPath TapeView WidthControl WidthReturn CountControl TapeReader

def front (m : Bool) (k d : Nat) (g : Word) := lead m k ++ (plain d ++ false :: g)

theorem layout (m : Bool) (k d : Nat) (g w : Word) (p : State) :
    TapeShift.shift 1 (view p (leftSide m k d 0 g) (suffixCells w)) =
      ⟨p,(front m k d g).length,Machine.initialTape (front m k d g ++ w)⟩ := by
  have e : leftSide m k d 0 g = (raw 3 (front m k d g)).reverse ++ [.blank] := by
    simp [front,leftSide,CountControl.guard,rest,used,units,raw,WidthPass.zero,List.append_assoc]
  rw [e]
  exact TapeShift.cursor ..

theorem reads (m : Bool) (k d : Nat) (g w : Word) (pos : 0 < d) :
    let a := front m k d g
    Reads (machine m) (a ++ w) a.length (many (CountItem.item m) d w)
      (d * CountLoop.budget (a ++ w).length) := by
  cases d with
  | zero => contradiction
  | succ d =>
    let a := front m k (d+1) g
    have cap : CountLoop.cap m k (d+1) 0 g w (a ++ w).length := by
      simp only [CountLoop.cap,a,front,List.length_append,plain,List.length_replicate,List.length_cons]
      omega
    cases e : many (CountItem.item m) (d+1) w with
    | none =>
      obtain ⟨t,le,⟨p,j,v⟩,h,b⟩ := CountLoop.rejected cap e
      have path := TapeShift.translate 1 h
      rw [cursor,layout] at path
      exact ⟨t,le,_,_,p,path,b⟩
    | some r =>
      obtain ⟨z,eq,t,le,h⟩ := CountLoop.consumed cap e
      have path := TapeShift.translate 1 h
      rw [cursor,layout,layout] at path
      have endPos : front m k (d+1) (g ++ z) = a ++ z := by simp [a,front,List.append_assoc]
      rw [endPos,List.append_assoc,← eq] at path
      exact TapeReader.success (u := a ++ z) (by rw [List.append_assoc,eq])
        (by simp [a]) le ⟨9,path,rfl⟩

def limit (n : Nat) := n * CountLoop.budget n

theorem bounded (m : Bool) (k d : Nat) (g w : Word) (pos : 0 < d) :
    let a := front m k d g
    Reads (machine m) (a ++ w) a.length (many (CountItem.item m) d w)
      (limit (a ++ w).length) := by
  apply mono (reads m k d g w pos)
  apply Nat.mul_le_mul_right
  simp only [front,List.length_append,plain,List.length_replicate]
  omega

theorem quadratic (n : Nat) : limit n ≤ 4*(n+2)^2 := by
  simp only [limit,CountLoop.budget,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_left_comm n 3]
  omega

end ATL.Complexity.CountReader
