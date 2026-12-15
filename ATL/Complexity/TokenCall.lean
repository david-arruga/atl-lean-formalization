import ATL.Complexity.BankPush
import ATL.Complexity.AtomReader
import ATL.Complexity.BitDispatch

/-! A token check with a pending bank. Children are added here.
The common loop removes the parent after every successful check. -/
namespace ATL.Complexity.TokenCall
open Encoding Block Skip DecisionLink DecisionSeq TapeReader RowBank

abbrev Parser := Word → Option (Nat × Word)
variable {n : Nat}

def Runs (M : Machine n 9) (s : Word) (i j : Nat) (o : Option (Nat × Word)) (B : Nat) :=
  ∃ t ≤ B, ∃ l v, Call M i (supplied j s) t o.isSome l v ∧
    ∀ d r, o = some (d,r) → l+r.length = s.length ∧ v = supplied (j+d) s

def headWord (k p : Positive) (g tag : Word) :=
  FieldGap.headers ⟨1,by decide⟩ k p ++ g ++ tag

def Spec (k p : Positive) (M : Machine n 9) (tag : Word) (f : Parser) (B : Nat → Nat) :=
  ∀ (g w : Word) (j : Nat), let a := headWord k p g tag
    j ≤ (a ++ w).length + 1 → Runs M (a ++ w) a.length j (f w) (B (a ++ w).length)

def body (f : Reader) (d : Nat) : Parser := fun w => (f w).map (fun r => (d,r))
abbrev action (M : Machine n 8) (d : Nat) :=
  follow (GapControl.sim M 1) (BankPush.add d).2

def cost (n : Nat) := AtomReader.cost n * (n+3) + 2*(2*(n+1+2+n)+3)

theorem payload {M : Machine n 8} {u w : Word} {d j : Nat} {f : Reader}
    (h : Reads M (u ++ w) u.length (f w) (AtomReader.cost (u ++ w).length))
    (arity : d ≤ 2) (room : j ≤ (u ++ w).length+1) :
    Runs (action M d) (u ++ w) u.length j (body f d w) (cost (u ++ w).length) := by
  let s := u ++ w
  change j ≤ s.length+1 at room
  have cap := Nat.mul_le_mul_left (AtomReader.cost s.length) (show j+2 ≤ s.length+3 by omega)
  unfold body Runs
  cases e : f w with
  | none =>
    rw [e] at h
    obtain ⟨t,le,_,_,x⟩ := h
    obtain ⟨b,l,p⟩ := shifted j x
    exact ⟨b,Nat.le_trans (Nat.le_trans (Nat.le_trans l (Nat.mul_le_mul_right _ le)) cap)
      (Nat.le_add_right ..),_,_,fail _ p,by simp⟩
  | some r =>
    rw [e] at h
    obtain ⟨eq,len,t,le,x⟩ := h
    obtain ⟨b,l,p⟩ := shifted j x
    let a := s.take (s.length-r.length)
    have split : s = a ++ r := by
      change s.drop (s.length-r.length) = r at eq
      exact (List.take_append_drop _ _).symm.trans (by rw [eq])
    have al : a.length = s.length-r.length := by simp [a]
    have addr : GapTape.addr (interval j) ((s.length-r.length : Nat) : Int)-j = a.length := by
      rw [al]; unfold GapTape.addr interval; dsimp only; rw [if_neg (by omega)]; omega
    rw [layout,addr] at p
    obtain ⟨c,lc,y⟩ := BankPush.children d j a r
    rw [← split] at y
    have bd := Nat.le_trans (Nat.le_trans l (Nat.mul_le_mul_right _ le)) cap
    have z := Nat.le_trans lc (Nat.mul_le_mul arity
      (show 2*(j+d+a.length)+3 ≤ 2*(s.length+1+2+s.length)+3 by omega))
    refine ⟨_,Nat.add_le_add bd z,_,_,pass p y,?_⟩
    intro i v hv
    cases hv
    exact ⟨by change (a.length : Int)+r.length = s.length; rw [split,List.length_append]; omega,rfl⟩

end ATL.Complexity.TokenCall
