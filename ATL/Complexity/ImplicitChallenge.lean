import ATL.Complexity.ImplicitSequential

/-! One extra player chooses a history position or requests the counterexample test. All tableau variables stay binary. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

def menus (m p : Nat) : Menus (m+1) :=
  Fin.lastCases ⟨p+1,by omega⟩ (fun _ => ⟨2,by decide⟩)

def move (v : Fin m → Bool) (t : Fin (p+1)) : Joint (menus m p) :=
  Fin.lastCases (motive:=fun i => Fin (menus m p i).val)
    (⟨t.val,by simp [menus]⟩)
    (fun i => ⟨(v i).toNat,by simp [menus]; cases v i <;> decide⟩)

def bits (d : Joint (menus m p)) (i : Fin m) := (d i.castSucc).val == 1
def test (d : Joint (menus m p)) : Fin (p+1) :=
  ⟨(d (Fin.last m)).val,by simpa [menus] using (d (Fin.last m)).isLt⟩

theorem atBit (v : Fin m → Bool) (t : Fin (p+1)) (i : Fin m) :
    (move v t i.castSucc).val = (v i).toNat := by simp [move]

theorem atLast (v : Fin m → Bool) (t : Fin (p+1)) :
    (move v t (Fin.last m)).val = t.val := by simp [move]

theorem onto (d : Joint (menus m p)) : move (bits d) (test d) = d := by
  funext i
  apply Fin.ext
  induction i using Fin.lastCases with
  | last => rw [atLast]; rfl
  | cast j =>
    rw [atBit,bits]
    have a : (d j.castSucc).val < 2 := by simpa [menus] using (d j.castSucc).isLt
    by_cases h : (d j.castSucc).val = 1
    · simp [h]
    · simp [show (d j.castSucc).val = 0 by omega]

def mix (l : Nat) (v w : Fin m → Bool) (i : Fin m) := if i.val < l then v i else w i

theorem join (h : l ≤ m) (v w : Fin m → Bool) (s t : Fin (p+1)) :
    merge (Projection.first l (m+1)) (move v s) (move w t) = move (mix l v w) t := by
  funext i
  apply Fin.ext
  induction i using Fin.lastCases with
  | last => simp [merge,Projection.first,Nat.not_lt.mpr h,atLast]
  | cast i =>
    by_cases e : i.val < l <;> simp [merge,Projection.first,e,atBit,mix]

def raiseGuard : Guard m → Guard (m+1)
  | .top => .top
  | .atom i t => .atom i.castSucc t
  | .neg f => .neg (raiseGuard f)
  | .conj f g => .conj (raiseGuard f) (raiseGuard g)
  | .disj f g => .disj (raiseGuard f) (raiseGuard g)

theorem eval (f : Guard m) (v : Fin m → Bool) (t : Fin (p+1)) :
    (raiseGuard f).eval (Guarded.values (move v t)) = f.eval (fun i => (v i).toNat) := by
  induction f <;> simp [raiseGuard,Guard.eval,Guarded.values,atBit, *]

end ATL.Complexity.Implicit.Hard
