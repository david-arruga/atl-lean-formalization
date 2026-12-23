import ATL.Encoding.ArrivalCommonStrideStream

/-! Load both unary operands and both binary registers. Arbitrary
trailing commands and the reversed output prefix are preserved. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stream
open Stack Stride

def state (q : Control) (u o : Word) (n w : Nat) (l r a g v : Word) : Local.State Control :=
  ⟨q,{ uniform [] with
    player := u, usedPlayer := o, menu := unary n, width := unary w,
    left := l, right := r, bits := a, dst := g, hits := v }⟩

def waiting (u o : Word) := state .fetch u o 0 0 [] [] [] [] []

theorem blocks (u o : Word) (n k : Nat) :
    Local.run machine (n+1) (state .blocks (putHeader n u) o k 0 [] [] [] [] []) =
      state .span u o (k+n) 0 [] [] [] [] [] := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Local.run]
    change Local.run machine (n+1) (state .blocks (putHeader n u) o (k+1) 0 [] [] [] [] []) = _
    rw [ih,show k+1+n = k+n.succ by omega]

theorem span (u o : Word) (n w k : Nat) :
    Local.run machine (w+1) (state .span (putHeader w u) o n k [] [] [] [] []) =
      state .pair u o n (k+w) [] [] [] [] [] := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
    rw [Local.run]
    change Local.run machine (w+1) (state .span (putHeader w u) o n (k+1) [] [] [] [] []) = _
    rw [ih,show k+1+w = k+w.succ by omega]

theorem load (u o : Word) (n w : Nat) (a g l r : Word) (h : a.length = g.length) :
    Local.run machine (3*a.length+1) (state .pair (pairs a g ++ u) o n w l r [] [] []) =
      embed u o (st .setup 0 n w 0 [] [] (a.reverse ++ l) (g.reverse ++ r) [] []) := by
  induction a generalizing g l r with
  | nil => cases g <;> first | rfl | simp at h
  | cons x a ih =>
    cases g with
    | nil => simp at h
    | cons y g =>
      rw [List.length_cons,Nat.mul_succ,Local.run,Local.run,Local.run]
      change Local.run machine (3*a.length+1)
        (state .pair (pairs a g ++ u) o n w (x::l) (y::r) [] [] []) = _
      rw [ih _ _ _ (by simpa using h)]
      simp [List.append_assoc]

def loading (p : Plan) := (p.blocks+1) + (p.span+1) + (3*p.bits+1) + 1

theorem prepare (u o : Word) (p : Plan) :
    Local.run machine (loading p) (waiting (code (.cell p) ++ u) o) =
      embed u o p.input := by
  have h := load u o p.blocks p.span (reg p.bits p.origin) (reg p.bits p.gap)
    [] [] (by simp [Stride.length])
  simp only [Stride.length,List.append_nil] at h
  rw [loading,Local.run,Local.add,Local.add machine (p.blocks+1),code,List.cons_append,
    ← putHeader_append,← putHeader_append]
  change Local.run machine _ (Local.run machine _ (Local.run machine (p.blocks+1)
    (state .blocks (putHeader p.blocks (putHeader p.span
      (pairs (reg p.bits p.origin) (reg p.bits p.gap) ++ u))) o 0 0 [] [] [] [] []))) = _
  rw [blocks,Nat.zero_add,span,Nat.zero_add]
  exact h

end ATL.Encoding.Listed.Forward.Common.Restricted.Stream
