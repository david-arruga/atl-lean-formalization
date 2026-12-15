import ATL.Complexity.UnaryHeader

/-! Any fixed number of positive headers. The count is compiled into
finite control, while the header values remain on the input tape. -/
namespace ATL.Complexity.HeaderSequence
open Encoding Block InputCursor TickPath DecisionLink DecisionSeq

variable {a n k : Nat} {s : Tape a} {i : Int} {w r : Word}

def read : Nat → Word → Option Word
  | 0, w => some w
  | k+1, w => do
    let (_,t) ← positive.read w
    read k t

def size : Nat → Nat
  | 0 => 1
  | k+1 => 4+(size k+1)

def machine (a : Nat) : (k : Nat) → Machine (size k) a
  | 0 => stop a true
  | k+1 => follow (UnaryHeader.scan a) (machine a k)

theorem success (h : At s i w) (ok : read k w = some r) :
    r.length ≤ w.length ∧ At s (i+(w.length-r.length : Nat)) r ∧
    Call (machine a k) i s (w.length-r.length) true (i+(w.length-r.length : Nat)) s := by
  induction k generalizing i w with
  | zero =>
    cases ok
    simp only [Nat.sub_self,Int.natCast_zero,Int.add_zero,machine]
    exact ⟨Nat.le_refl _,h,stopped ..⟩
  | succ k ih =>
    simp only [read,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨d,t⟩,hd,e⟩ := ok
    obtain ⟨first,next,len⟩ := UnaryHeader.success h hd
    obtain ⟨le,last,tail⟩ := ih next e
    have both := pass first tail
    have pos : i+((d.val+1 : Nat) : Int)+(t.length-r.length : Nat) =
        i+(w.length-r.length : Nat) := by omega
    rw [pos] at last both
    rw [show d.val+1+(t.length-r.length) = w.length-r.length by omega] at both
    exact ⟨by omega,last,both⟩

theorem failure (h : At s i w) (bad : read k w = none) :
    ∃ t, 0 < t ∧ t ≤ w.length+1 ∧ Call (machine a k) i s t false (i+(t-1 : Nat)) s := by
  induction k generalizing w i with
  | zero => contradiction
  | succ k ih =>
    rw [read] at bad
    cases e : positive.read w with
    | none =>
      obtain ⟨t,pos,le,p⟩ := UnaryHeader.failure h e
      exact ⟨t,pos,le,fail (machine a k) p⟩
    | some pair =>
      obtain ⟨d,u⟩ := pair
      rw [e] at bad
      obtain ⟨first,next,len⟩ := UnaryHeader.success h e
      obtain ⟨t,pos,le,last⟩ := ih next bad
      refine ⟨d.val+1+t,by omega,by omega,?_⟩
      rw [show i+((d.val+1+t-1 : Nat) : Int) = i+((d.val+1 : Nat) : Int)+(t-1 : Nat) by omega]
      exact pass first last

/-- Standalone first halt, including an exhausted input and k = 0. -/
theorem complete (a k : Nat) (w : Word) :
    let M := machine a k
    ∃ t, t ≤ w.length+1 ∧ M.FirstHalt w t (read k w).isSome ∧
      (M.run w t).tape = Machine.initialTape w ∧
      match read k w with
      | none => (M.run w t).head = (t-1 : Nat)
      | some r => w.length = t + r.length ∧ (M.run w t).head = t := by
  cases e : read k w with
  | none =>
    obtain ⟨t,_,le,p⟩ := failure (start a w) e
    obtain ⟨halt,head,tape⟩ := initial p
    exact ⟨t,le,halt,tape,by simpa using head⟩
  | some r =>
    obtain ⟨le,_,p⟩ := success (start a w) e
    obtain ⟨halt,head,tape⟩ := initial p
    exact ⟨w.length-r.length,by omega,halt,tape,by omega,by simpa using head⟩

theorem linear (a k : Nat) :
    (machine a k).DecidesWithin (fun w => (read k w).isSome = true) (fun n => n+1) := by
  intro w
  obtain ⟨t,le,halt,_⟩ := complete a k w
  exact ⟨t,le,_,halt,Iff.rfl⟩

end ATL.Complexity.HeaderSequence
