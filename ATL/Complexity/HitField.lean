import ATL.Complexity.GameQuery
import ATL.Complexity.RegionAnswer

/-! A truth vector immediately to the left of the original word.
Two temporary boundary cells isolate one big-endian successor field. -/
namespace ATL.Complexity.HitField
open Encoding RegionPass AtomSite DecisionLink RegionTape LabelShuttle

variable {q : Nat} (w : Word) (r : Report q) (j : Nat)

def top (q : Nat) := -(q : Int)
def left (j : Nat) := (j : Int)-1

def source : Tape 21 := fun i =>
  if i < 0 then
    if h : (i-top q).toNat < q ∧ top q ≤ i then .input (atS r ⟨_,h.1⟩) else .blank
  else Machine.initialTape w i

def tape := write (write (source w r) (j+indexWidth q : Nat) .blank) (left j) AtomRegister.fence

theorem bit (pos : 0 < j) (i : Fin q) : tape w r j (top q+i.val) = .input (atS r i) := by
  have lt : top q+i.val < 0 := by unfold top; omega
  have a : (top q+i.val-top q).toNat = i.val := by omega
  simp [tape,write,source,if_neg (show top q+i.val ≠ left j by unfold left; omega),
    show top q+i.val ≠ (j : Int)+(indexWidth q : Int) by omega,lt,a,i.isLt,show top q ≤ top q+i.val by omega]

theorem clear (pos : 0 < j) (le : j ≤ w.length) :
    gap (tape w r j) (top q) (left j) := by
  intro i l u
  by_cases h : i < 0
  · let z : Fin q := ⟨(i-top q).toNat,by unfold top at *; omega⟩
    rw [← show top q+z.val = i by unfold z; dsimp; omega,bit _ _ _ pos,free]
    cases atS r z <;> decide
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  unfold left at *
  rw [tape,write,if_neg (by unfold left; omega),write,if_neg (by omega),source,if_neg (by omega),
    Machine.initialTape_get _ _ (by omega),free]
  cases w[a] <;> decide

theorem digits (i : Fin q) (v : Word) (e : w.drop j = putIndex i v)
    (n : Nat) (lt : n < (codeword i).length) :
    tape w r j (left j+(codeword i).length-n) = .input (codeword i)[n]! := by
  let bs := putIndex i []
  let t := bs.length-1-n
  have len : bs.length = indexWidth q := by simp [bs,putIndex_length]
  have u : t < bs.length := by rw [size] at lt; unfold t; omega
  have eq : (codeword i)[n]! = bs[t] := by
    rw [getElem!_pos (codeword i) n lt]
    exact List.getElem_reverse lt
  have a : w.drop j = bs ++ v := by rw [e]; exact putIndex_append i [] v
  have b := congrArg List.length a
  rw [List.length_drop,List.length_append] at b
  have g : j+t < w.length := by omega
  have f : w[j+t] = bs[t] := by
    have d : t < (w.drop j).length := by rw [a,List.length_append]; omega
    have c : (w.drop j)[t] = w[j+t] := List.getElem_drop
    rw [← c]
    simp [a,List.getElem_append_left u]
  rw [eq,size,show left j+indexWidth q-n = ((j+t : Nat) : Int) by
    rw [size] at lt; unfold left t; omega]
  rw [tape,write,if_neg (by unfold left; omega),write,if_neg (by omega),source,
    if_neg (by omega),Machine.initialTape_get _ _ g,f]

end ATL.Complexity.HitField
