import ATL.Encoding.ArrivalPreambleIdentity

/-! Exact prefix and first halt through the last identity field,
including erasure of the counter. Only the target width and output survive. -/
namespace ATL.Encoding.Listed.Forward.Preamble
open MenuControl Slices

theorem erase (a o : Word) (w : Nat) :
    Local.run prog a.length (reg .erase 0 w o a []) = reg .erase 0 w o [] [] := by
  induction a with
  | nil => rfl
  | cons x a ih => exact ih

def sendTime (d w : Nat) := (d+1) + ((w-d+1) + ((w+1) + (d+1)))

def price (q u : Nat) :=
  let d := indexWidth q
  let w := indexWidth u
  ((u+1) + ((q+1) + (sendTime d w + ((d+1) +
    (q*(2*d+3) + ((finalBits q).length+1)))))) + 1

def bits {u : Nat} (o : Word) (q : Nat) (j : Fin u) :=
  o ++ putHeader u [] ++ putHeader q [] ++ putIndex j [] ++ ids q

theorem complete {q u : Nat} (i : Fin q) (j : Fin u) (o : Word)
    (h : q ≤ u) (e : i.val = j.val) :
    let x := boot (push (putIndex i []) []) (push o []) u q (indexWidth q) (indexWidth u)
    let y := reg .done 0 (indexWidth u) (push (bits o q j) []) [] []
    Local.run prog (price q u) x = y ∧
    ∀ n, prog.final (Local.run prog n x).pc = true ↔ price q u ≤ n := by
  intro x y
  have l : (putIndex i []).length = indexWidth q := by simp [putIndex_length]
  have z := point (putIndex i [])
    (push (putHeader q []) (push (putHeader u []) (push o []))) q (indexWidth q) (indexWidth u)
    (by rw [l]; exact mono q u h)
  rw [l,extend i j h e] at z
  have a : Local.run prog (price q u - 1) x =
      reg .erase 0 (indexWidth u) (push (bits o q j) []) [] [] := by
    unfold price x
    dsimp only
    rw [Nat.add_sub_cancel,Local.add,capacity,Local.add,keys,Nat.zero_add,sendTime,
      Local.add,z,Local.add,zero,List.append_nil,Local.add,identity _ _ _ (by have := i.isLt; omega)]
    have g := erase (finalBits q) (push (bits o q j) []) (indexWidth u)
    simp only [bits,push_append] at g ⊢
    exact g
  exact Local.halt _ a rfl rfl rfl

end ATL.Encoding.Listed.Forward.Preamble
