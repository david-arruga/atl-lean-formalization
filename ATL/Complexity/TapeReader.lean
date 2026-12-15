import ATL.Complexity.RowHandoff

/-! A reader works on the original word, even if its entry is in the
middle. Successful output is a suffix position and the original tape.
Rejection is terminal and does not promise a reusable tape. -/
namespace ATL.Complexity.TapeReader
open Encoding DecisionLink DecisionSeq

variable {n m a : Nat} {M : Machine n a} {N : Machine m a} {w : Word} {i B C : Nat}
  {out : Option Word}

def Reads (M : Machine n a) (w : Word) (i : Nat) (out : Option Word) (B : Nat) : Prop :=
  match out with
  | none => ∃ t ≤ B, ∃ j v, Call M i (Machine.initialTape w) t false j v
  | some r => w.drop (w.length-r.length) = r ∧ i+r.length ≤ w.length ∧
      ∃ t ≤ B, Call M i (Machine.initialTape w) t true (w.length-r.length : Nat)
        (Machine.initialTape w)

theorem success {u r : Word} {t : Nat} (e : w = u ++ r) (le : i ≤ u.length)
    (bound : t ≤ B) (h : Call M i (Machine.initialTape w) t true u.length (Machine.initialTape w)) :
    Reads M w i (some r) B := by
  subst w
  rw [Reads,List.length_append,Nat.add_sub_cancel,List.drop_left]
  exact ⟨rfl,Nat.add_le_add_right le _,t,bound,h⟩

theorem mono (h : Reads M w i out B) (le : B ≤ C) : Reads M w i out C := by
  cases out with
  | none =>
    obtain ⟨t,l,p⟩ := h
    exact ⟨t,Nat.le_trans l le,p⟩
  | some r =>
    obtain ⟨a,b,t,l,p⟩ := h
    exact ⟨a,b,t,Nat.le_trans l le,p⟩

theorem chain {f : Word → Option Word} (h : Reads M w i out B)
    (tail : ∀ r, out = some r → Reads N w (w.length-r.length) (f r) C) :
    Reads (follow M N) w i (out.bind f) (B+C) := by
  cases out with
  | none =>
    obtain ⟨t,le,j,v,p⟩ := h
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),j,v,fail N p⟩
  | some r =>
    obtain ⟨_,len,t,le,p⟩ := h
    have g := tail r rfl
    rw [Option.bind_some]
    cases e : f r with
    | none =>
      rw [e] at g
      obtain ⟨u,l,j,v,q⟩ := g
      exact ⟨t+u,Nat.add_le_add le l,j,v,pass p q⟩
    | some s =>
      rw [e] at g
      obtain ⟨a,b,u,l,q⟩ := g
      exact ⟨a,by omega,t+u,Nat.add_le_add le l,pass p q⟩

theorem first_halt (h : Reads M w 0 out B) :
    ∃ t ≤ B, M.FirstHalt w t out.isSome ∧ ∀ r, out = some r →
      (M.run w t).head + (r.length : Int) = w.length ∧
      (M.run w t).tape = Machine.initialTape w := by
  cases out with
  | none =>
    obtain ⟨t,le,_,_,p⟩ := h
    exact ⟨t,le,(initial p).1,by simp⟩
  | some r =>
    obtain ⟨_,len,t,le,p⟩ := h
    obtain ⟨halt,head,tape⟩ := initial p
    refine ⟨t,le,halt,?_⟩
    intro v hv
    cases hv
    exact ⟨by omega,tape⟩

end ATL.Complexity.TapeReader
