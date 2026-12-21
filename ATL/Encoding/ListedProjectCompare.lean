import ATL.Encoding.ListedProjectIntersection

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

theorem compare (x y w a l : Word) (s : Data) (g : Flags) (b v e : Bool)
    (len : x.length = y.length) :
    drive (x.length+1)
      (st (.bit b v e) g {s with menu := x++w,left := a,right := y,spent := l}) =
    st (.back b (v || (e && decide (x=y)))) g
      {s with menu := w,left := push x a,right := [],spent := push y l} := by
  induction x generalizing y a l e with
  | nil =>
    cases y with
    | nil => cases e <;> rfl
    | cons => simp at len
  | cons c x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      have t := ih y (c::a) (d::l) (e && some c == some d) (Nat.succ.inj len)
      have eq : (e && some c == some d && decide (x=y)) =
          (e && decide (c::x=d::y)) := by
        cases c <;> cases d <;> simp
      rw [eq] at t
      rw [show c::x = [c]++x from rfl,show d::y = [d]++y from rfl,push_append,push_append]
      apply more
      exact t

theorem back (l u : Word) (s : Data) (g : Flags) (b v : Bool) :
    drive (l.length+1) (st (.back b v) g {s with spent := l,right := u}) =
    st (.item b v) g {s with spent := [],right := push l u} := by
  induction l generalizing u with
  | nil => rfl
  | cons c l ih =>
    rw [show c::l = [c]++l from rfl,push_append]
    apply more
    exact ih (c::u)

def code (t : Fin q) := putIndex t []

theorem width (t : Fin q) : (code t).length = indexWidth q := by
  simp [code,putIndex_length]

theorem one (x : Fin q) (u w a o : Word) (i j n : Nat) (g : Flags) (b v : Bool)
    (h : u.length = indexWidth q) :
    drive (2*indexWidth q+3)
      (st (.item b v) g (data (code x ++ w) a u o i j (n+1))) =
    st (.item b (v || decide (code x=u))) g (data w (push (code x) a) u o i j n) := by
  let s := data w a u o i j n
  have xh := compare (code x) u w a [] s g b v true ((width x).trans h.symm)
  rw [width,Bool.true_and] at xh
  have th := back (push u []) [] (data w (push (code x) a) u o i j n)
    g b (v || decide (code x=u))
  rw [show (push u []).length = indexWidth q by simp [push,h],
    show push (push u []) [] = u by simp [push]] at th
  rw [show 2*indexWidth q+3 = (indexWidth q+1+(indexWidth q+1))+1 by omega]
  apply more
  exact join xh th

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
