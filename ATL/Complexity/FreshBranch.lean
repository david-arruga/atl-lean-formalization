import ATL.Complexity.FreshInsert

/-! Each successful branch rewrites one token and leaves the unread
suffix intact. The prefix already contains the new player header. -/
namespace ATL.Complexity.FreshBranch
open Encoding Block Instructions DecisionLink DecisionSeq BitDispatch FreshCode
variable {k n m : Nat} {p : Positive}

def count (k : Nat) : Positive := ⟨k+1,Nat.succ_pos _⟩
def front (k : Nat) (p : Positive) (g : Word) :=
  FieldGap.headers TokenLeaf.dummy (count k) p ++ g

abbrev Parser (k p : Nat) := Word → Option (Op k p × Word)
def fork (f g : Parser k n) : Parser k n
  | [] => none
  | false :: r => f r
  | true :: r => g r

def cost (b : Nat) := 2*b+3 + AtomReader.cost (b+1)

def Spec (k : Nat) (p : Positive) (M : Machine n 8) (tag : Word)
    (f : Parser k p.val) (d : Nat) :=
  ∀ g w : Word,
    let a := front k p g
    let u := a ++ tag
    ∃ t ≤ d + cost (u ++ w).length, ∃ l v,
      Call M u.length (Machine.initialTape (u ++ w)) t (f w).isSome l v ∧
      ∀ o r, f w = some (o,r) →
        tag ++ w = put o r ∧ l = (a ++ put (wide o) []).length ∧
        v = Machine.initialTape (a ++ put (wide o) r)

theorem choice {M : Machine n 8} {N : Machine m 8} {tag : Word}
    {f g : Parser k p.val} {d : Nat}
    (x : Spec k p M (tag ++ [false]) f d) (y : Spec k p N (tag ++ [true]) g d) :
    Spec k p (branch M N) tag (fork f g) (d+1) := by
  intro u w a b
  have z := InputCursor.skip b (InputCursor.start 8 (b ++ w))
  rw [Int.zero_add] at z
  cases w with
  | nil => exact ⟨1,by omega,_,_,blank M N (InputCursor.empty z),by simp [fork]⟩
  | cons bit w =>
    have next {q : Nat} {Q : Machine q 8} {h : Parser k p.val}
        (s : Spec k p Q (tag ++ [bit]) h d) :=
      s u w
    have e : front k p u ++ (tag ++ [bit]) = b ++ [bit] := (List.append_assoc ..).symm
    cases bit
    · have h := next x
      dsimp only at h
      rw [e,List.append_assoc b,List.singleton_append,List.length_append (as := b) (bs := [_]),
        List.length_singleton,Int.natCast_add,Int.natCast_one] at h
      obtain ⟨t,le,l,v,c,post⟩ := h
      exact ⟨_,by omega,l,v,zero N (InputCursor.head z) c,by simpa [fork] using post⟩
    · have h := next y
      dsimp only at h
      rw [e,List.append_assoc b,List.singleton_append,List.length_append (as := b) (bs := [_]),
        List.length_singleton,Int.natCast_add,Int.natCast_one] at h
      obtain ⟨t,le,l,v,c,post⟩ := h
      exact ⟨_,by omega,l,v,one M (InputCursor.head z) c,by simpa [fork] using post⟩

end ATL.Complexity.FreshBranch
