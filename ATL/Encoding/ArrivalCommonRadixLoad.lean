import ATL.Encoding.ArrivalCommonRadixControl

/-! The loader consumes a unary register width and a reversed operand
frame. The tape used for the tail of the row is never rewound. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow
open Stack

def state (q : PC) (u o v : Word) (b w : Nat) (a g h : Word) : Local.State PC :=
  let pad := List.replicate b false
  ⟨q,{ uniform [] with
    left := u, usedPlayer := o, player := v, action := pad, right := pad,
    spent := unary w, bits := a, dst := g, hits := h }⟩

def waiting (u o : Word) := state .fetch u o [] 0 0 [] [] []

theorem pad (u o : Word) (n b : Nat) :
    Local.run machine (n+1) (state .pad (putHeader n u) o [] b 0 [] [] []) =
      state .read u o [] (b+n) 0 [] [] [] := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [show b+n.succ = b+1+n by omega]
    exact ih (b+1)

theorem load (u o v z : Word) (b : Nat) :
    Local.run machine (2*v.length+1) (state .read (frame v ++ u) o z b 0 [] [] []) =
      state (.call (.product .blocks .init)) u o (v.reverse ++ z) b 0 [] [] [] := by
  induction v generalizing z with
  | nil => rfl
  | cons x v ih =>
    rw [List.length_cons,Nat.mul_succ,Local.run,Local.run]
    change Local.run machine (2*v.length+1) (state .read (frame v ++ u) o (x::z) b 0 [] [] []) = _
    rw [ih]
    simp [List.append_assoc]

def loading (p : Setup.Args) := (indexWidth p.domain+1) + (2*p.source.length+1) + 1

theorem prepare (u o : Word) (r : Request) :
    Local.run machine (loading r.p) (waiting (code (.cell r) ++ u) o) =
      embed u o r.p.start := by
  have h := load u o r.p.source.reverse [] (indexWidth r.p.domain)
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  rw [loading,Local.run,Local.add,code,List.cons_append,← putHeader_append]
  change Local.run machine _ (Local.run machine (indexWidth r.p.domain+1)
    (state .pad (putHeader (indexWidth r.p.domain) (frame r.p.source.reverse ++ u))
      o [] 0 0 [] [] [])) = _
  rw [pad,Nat.zero_add]
  exact h

end ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow
