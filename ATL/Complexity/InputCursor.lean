import ATL.Complexity.DecisionSeq
import ATL.Encoding.Block

/-! Local input windows on the decision tape. Only the suffix itself
and the immediately following blank are prescribed. -/
namespace ATL.Complexity.InputCursor
open DecisionLink TickPath Encoding

variable {a n : Nat} {s : Tape a} {i : Int} {w : Word} {b : Bool}

def At (s : Tape a) (i : Int) (w : Word) : Prop :=
  ∀ r : Nat, r ≤ w.length → s (i+r) =
    match w[r]? with
    | none => .blank
    | some bit => .input bit

theorem start (a : Nat) (w : Word) : At (Machine.initialTape (a := a) w) 0 w := by
  intro r _
  simp only [Int.zero_add,Machine.initialTape,if_neg (show ¬ (r : Int) < 0 by omega),Int.toNat_natCast]
  rfl

theorem empty (h : At s i []) : s i = .blank := by
  simpa using h 0 (Nat.zero_le _)

theorem head (h : At s i (b :: w)) : s i = .input b := by
  simpa using h 0 (Nat.zero_le _)

theorem tail (h : At s i (b :: w)) : At s (i+1) w := by
  intro r le
  have t := h (r+1) (by simpa using le)
  rw [show i+1+r = i+((r+1 : Nat) : Int) by omega]
  exact t

theorem skip (u : Word) (h : At s i (u ++ w)) : At s (i+u.length) w := by
  induction u generalizing i with
  | nil => simpa
  | cons b u ih =>
    rw [List.length_cons,show i+((u.length+1 : Nat) : Int) = i+1+u.length by omega]
    exact ih (tail h)

theorem unchanged {M : Machine n a} {p q : Fin n} {y : Symbol a} {m : Motion}
    (live : M.answer p = none) (read : s i = y)
    (cmd : M.transition p y = ⟨q,y,m⟩) :
    Path M ⟨p,i,s⟩ 1 ⟨q,i+m.offset,s⟩ := by
  have eq : M.tick ⟨p,i,s⟩ = ⟨q,i+m.offset,s⟩ := by
    simp only [Machine.tick,live,read,cmd]
    congr 1
    funext j
    split
    · subst j; exact read.symm
    · rfl
  rw [← eq]
  exact TickPath.step live

end ATL.Complexity.InputCursor
