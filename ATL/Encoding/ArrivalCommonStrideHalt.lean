import ATL.Encoding.ArrivalCommonStrideLoop

/-! Exact first halt on simultaneous tapes from the prepared layout. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stride
open Pipeline.Finite

noncomputable instance : Cover (Local.Phase PC) where
  all := Cover.all.map Local.Phase.fetch ++ applyAll (Cover.all.map Local.Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)

theorem finite : ∃ phases : List (Local.Phase PC), ∀ q, q ∈ phases :=
  ⟨Cover.all,Cover.mem⟩

theorem flip (w b x y : Nat) (o h : Word) :
    Local.run prog o.length (st .flip 0 w 0 (reg b x) (reg b y) [] [] h o) =
      st .flip 0 w 0 (reg b x) (reg b y) [] [] (o.reverse ++ h) [] := by
  induction o generalizing h with
  | nil => rfl
  | cons v o ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog o.length (st .flip 0 w 0 (reg b x) (reg b y) [] [] (v::h) o) = _
    rw [ih]
    simp [List.append_assoc]

def output (n w b x y : Nat) := payload b (Blocks.runs x n (w+y) w)

theorem output_length (n w b x y : Nat) : (output n w b x y).length = n*w*b := by
  unfold output payload Blocks.runs
  rw [ProfileRank.length_fixed _ _ b (by simp [length]),
    ProfileRank.length_fixed _ _ w (by simp),List.length_range]

/-- Includes setup, the empty block test, final reversal and the
last live transition. A Local step takes two physical ticks. -/
def time (n w b : Nat) := (b+1) + n*blockTime b w + 1 + n*w*b + 1

theorem complete (n w b x y : Nat) :
    Local.run prog (time n w b) (start n w b x y) =
      finish w b (x+n*(w+y)) y (output n w b x y) ∧
    ∀ t, prog.final (Local.run prog t (start n w b x y)).pc = true ↔ time n w b ≤ t := by
  have a := setup n w (reg b x).reverse (reg b y).reverse [] [] (by simp [length])
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,length] at a
  let v := output n w b x y
  let z := x+n*(w+y)
  have f := flip w b z y v.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,show v.length = _ from
    output_length n w b x y] at f
  apply Local.halt prog (y := st .flip 0 w 0 (reg b z) (reg b y) [] [] v [])
  · rw [Local.add,Local.add prog _ 1,Local.add prog (b+1),start,a]
    change Local.run prog _ (Local.run prog 1
      (Local.run prog (n*blockTime b w) (ready .block n w 0 b x y []))) = _
    rw [loop,List.append_nil]
    exact f
  · rfl
  · rfl
  · rfl

theorem physical (n w b x y : Nat) :
    Local.after prog (2*time n w b) (Local.install (start n w b x y)) =
      Local.install (finish w b (x+n*(w+y)) y (output n w b x y)) ∧
    ∀ t, Local.stopped prog (Local.after prog t (Local.install (start n w b x y))).phase =
      true ↔ 2*time n w b ≤ t :=
  Local.physical prog (complete n w b x y)

end ATL.Encoding.Listed.Forward.Common.Restricted.Stride
