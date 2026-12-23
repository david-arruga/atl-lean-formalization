import ATL.Encoding.ArrivalCommonStrideLoad

/-! Each call returns with the work tapes empty and the exact remaining
command stream. Costs include the handoff and every clearing pass. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stream
open Stride

variable (u o : Word)

theorem clear (w : Nat) (a g v : Word) :
    Local.run machine (w+1) (state .clear u o 0 w [] [] a g v) =
      state .erase u o 0 0 [] [] a g v := by
  induction w with
  | zero => rfl
  | succ w ih => exact ih

theorem erase (a g v : Word) (e : a.length = g.length) :
    Local.run machine (a.length+1) (state .erase u o 0 0 [] [] a g v) =
      state .collect u o 0 0 [] [] [] [] v := by
  induction a generalizing g with
  | nil => cases g <;> first | rfl | simp at e
  | cons x a ih =>
    cases g with
    | nil => simp at e
    | cons y g => exact ih g (by simpa using e)

theorem collect (v : Word) :
    Local.run machine (v.length+1) (state .collect u o 0 0 [] [] [] [] v) =
      waiting u (v.reverse ++ o) := by
  induction v generalizing o with
  | nil => rfl
  | cons x v ih =>
    rw [List.length_cons,Local.run]
    change Local.run machine (v.length+1) (state .collect u (x::o) 0 0 [] [] [] [] v) = _
    rw [ih]
    simp [List.append_assoc]

def clearing (p : Plan) := (p.span+1) + (p.bits+1) + (p.word.length+1) + 1

theorem cleanup (p : Plan) :
    Local.run machine (clearing p) (embed u o (p.result p.word)) =
      waiting u (p.word.reverse ++ o) := by
  let a := reg p.bits (p.origin+p.blocks*(p.span+p.gap))
  let g := reg p.bits p.gap
  have h := erase u o a g p.word (by simp [a,g,Stride.length])
  rw [show a.length = p.bits from Stride.length ..] at h
  rw [clearing,Local.run,Local.add,Local.add machine (p.span+1)]
  change Local.run machine _ (Local.run machine _ (Local.run machine (p.span+1)
    (state .clear u o 0 p.span [] [] a g p.word))) = _
  rw [clear,h,collect]

def cost : Command → Nat
  | .copy _ => 2
  | .cell p => loading p + Stride.time p.blocks p.span p.bits + clearing p

theorem one (c : Command) :
    Local.run machine (cost c) (waiting (code c ++ u) o) =
      waiting u ((bits c).reverse ++ o) := by
  cases c with
  | copy v => rfl
  | cell p =>
    have h := Local.segment prog machine (embed u o) (link u o)
      (complete p.blocks p.span p.bits p.origin p.gap)
    rw [cost,Local.add,Local.add machine (loading p),prepare]
    change Local.run machine _ (Local.run machine _ (embed u o (Stride.start p.blocks p.span p.bits p.origin p.gap))) = _
    rw [h]
    exact cleanup u o p

def total (cs : List Command) := (cs.map cost).sum

theorem many (cs : List Command) :
    Local.run machine (total cs) (waiting (cs.flatMap code ++ u) o) =
      waiting u ((cs.flatMap bits).reverse ++ o) := by
  induction cs generalizing o with
  | nil => rfl
  | cons c cs ih =>
    rw [total,List.map_cons,List.sum_cons,Local.add,List.flatMap_cons,List.append_assoc,
      one,← total,ih,List.flatMap_cons,List.reverse_append,List.append_assoc]

end ATL.Encoding.Listed.Forward.Common.Restricted.Stream
