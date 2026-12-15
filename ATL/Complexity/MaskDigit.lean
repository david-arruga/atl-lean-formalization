import ATL.Complexity.LeftWindow

/-! Digit-level correctness. Only the bit on the delimiter matters.
A cleared accumulator cannot become true again. -/
namespace ATL.Complexity.MaskDigit
open WidthControl WidthPass CountControl MenuCarry PairCell MaskControl UnaryAgreement
  LeftWindow DecisionLink

variable {s v : Tape 3} {i : Int} (m : Bits)

theorem unitsScan (xs ys : Strip) (len : xs.length = ys.length)
    (alpha : ∀ x ∈ xs, x = spent ∨ x = one) (a : Has s i xs) (b : Has v i ys)
    (ok act : Bool) :
    Segment (tape m s v) i xs.length (scan ok act)
      (scan (ok && (!act || xs == ys)) act) := by
  induction xs generalizing i ys ok with
  | nil =>
    have : ys = [] := by simpa using len.symm
    subst ys
    simpa using empty (scan ok act) i (tape m s v)
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨ax,a⟩ := a
      obtain ⟨byy,b⟩ := b
      have step := MaskControl.unit ok act (m i) x y (alpha _ (by simp))
        (s := tape m s v) (i := i) (by rw [tape,ax,byy])
      have tail := ih ys (by simpa using len)
        (fun z hz => alpha z (List.mem_cons_of_mem _ hz)) a b (ok && (!act || x == y))
      have combined := MaskControl.append step tail
      have eq : ((x :: xs) == (y :: ys)) = ((x == y) && (xs == ys)) := by
        apply Bool.eq_iff_iff.mpr
        simp
      rw [List.length_cons,Nat.add_comm,eq]
      cases act <;> simpa [Bool.and_assoc] using combined

theorem digitScan {u a j r : Nat} (widthEq : u+a = j+r)
    (h : Has s i (digit u a)) (g : Has v i (digit j r)) (ok prev : Bool) :
    Segment (tape m s v) i (digit u a).length (scan ok prev)
      (scan (ok && (!(m i) || u == j)) (m i)) := by
  rw [UnaryAgreement.split,Has] at h g
  have step := delimiter ok prev (m i) (s := tape m s v) (i := i) (by rw [tape,h.1,g.1])
  have tail := unitsScan m (body u a) (body j r) (by rw [width,width,widthEq])
    (alphabet u a) h.2 g.2 ok (m i)
  rw [masked widthEq] at tail
  rw [UnaryAgreement.split,List.length_cons,Nat.add_comm]
  exact MaskControl.append step tail

end ATL.Complexity.MaskDigit
