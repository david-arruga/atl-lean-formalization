import ATL.Encoding.ArrivalCommonStrideControl

/-! All register passes pay for the empty-stack test. The return pass
restores the gap and copies the original address only in emission mode. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stride
variable (n w p : Nat)

theorem setup (l r a g : Word) (e : l.length = r.length) :
    Local.run prog (l.length+1) (st .setup 0 n w 0 a g l r [] []) =
      st .block 0 n w 0 (l.reverse ++ a) (r.reverse ++ g) [] [] [] [] := by
  induction l generalizing r a g with
  | nil => cases r <;> first | rfl | simp at e
  | cons x l ih =>
    cases r with
    | nil => simp at e
    | cons y r =>
      rw [List.length_cons,Local.run]
      change Local.run prog (l.length+1) (st .setup 0 n w 0 (x::a) (y::g) l r [] []) = _
      rw [ih _ _ _ (by simpa using e)]
      simp [List.append_assoc]

variable (m : Nat)

theorem scan (s c : Bool) (a g l r h o : Word) (e : a.length = g.length) :
    Local.run prog (a.length+1) (st (.scan s c) m n w p a g l r h o) =
      st (.back s) m n w p [] [] ((plus s c a g).reverse ++ l)
        (g.reverse ++ r) (a.reverse ++ h) o := by
  induction a generalizing g l r h c with
  | nil => cases g <;> first | rfl | simp at e
  | cons x a ih =>
    cases g with
    | nil => simp at e
    | cons y g =>
      rw [List.length_cons,Local.run]
      change Local.run prog (a.length+1) (st (.scan s (carry s x y c)) m n w p a g
        (bit (digit s x y c)::l) (y::r) (x::h) o) = _
      rw [ih _ _ _ _ _ (by simpa using e)]
      simp [plus,List.append_assoc]

theorem back (s : Bool) (l r h a g o : Word) (e : l.length = r.length)
    (f : l.length = h.length) :
    Local.run prog (l.length+1) (st (.back s) m n w p a g l r h o) =
      st (if s then .item else .reset) m n w p (l.reverse ++ a)
        (r.reverse ++ g) [] [] [] (if s then h.reverse ++ o else o) := by
  induction l generalizing r h a g o with
  | nil =>
    cases r <;> cases h <;> simp at e f
    cases s <;> rfl
  | cons x l ih =>
    cases r with
    | nil => simp at e
    | cons y r =>
      cases h with
      | nil => simp at f
      | cons v h =>
        rw [List.length_cons,Local.run]
        have t : Local.step prog (st (.back s) m n w p a g (x::l) (y::r) (v::h) o) =
            st (.back s) m n w p (x::a) (y::g) l r h (if s then v::o else o) := by
          cases s <;> rfl
        rw [t,ih _ _ _ _ _ (by simpa using e) (by simpa using f)]
        cases s <;> simp [List.append_assoc]

theorem pass (s : Bool) (b x y : Nat) (o : Word) :
    Local.run prog (2*b+2) (ready (.scan s s) m n w p b x y o) =
      ready (if s then .item else .reset) m n w p b
        (if s then x+1 else x+y) y (if s then reg b x ++ o else o) := by
  have t := scan n w p m s s (reg b x) (reg b y) [] [] [] o (by simp [length])
  simp only [length,add,List.append_nil] at t
  rw [show 2*b+2 = (b+1)+(b+1) by omega,Local.add,ready,t]
  have u := back n w p m s (reg b (x + (if s then 0 else y) + s.toNat)).reverse
    (reg b y).reverse (reg b x).reverse [] [] o (by simp [length]) (by simp [length])
  simp only [List.length_reverse,length,List.reverse_reverse,List.append_nil] at u
  rw [u]
  cases s <;> rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Stride
