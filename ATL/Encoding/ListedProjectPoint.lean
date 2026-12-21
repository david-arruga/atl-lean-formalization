import ATL.Encoding.ListedProjectHeader

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

def pre (k p q : Nat) (i : Fin q) := putHeader k [] ++
  (putHeader p [] ++ (putHeader q [] ++ putIndex i []))

def headerTime (k p q : Nat) :=
  k+1 + (p+1) + (q+1) + (Gauge.widthTime q+1) + (indexWidth q+1) + (indexWidth q+1)

theorem header (k p q : Nat) (s : Fin q) (w : Word) :
    run (headerTime k p q) (boot (pre k p q s ++ w)) =
      (.loop,work w (push (pre k p q s) []) k p q (indexWidth q)) := by
  let x := putIndex s []
  have h : x.length = indexWidth q := by simp [x,putIndex_length]
  have a := players 0 k (putHeader p (putHeader q (x ++ w))) []
  have b := atoms k 0 p (putHeader q (x ++ w)) (push (putHeader k []) [])
  have c := states k p 0 q (x ++ w) (push (putHeader p []) (push (putHeader k []) []))
  rw [Nat.zero_add] at a b c
  let o := push (putHeader q []) (push (putHeader p []) (push (putHeader k []) []))
  have t := point k p q 0 x w o
  have r := restore k p q 0 (indexWidth q) w (push x o)
  rw [h,Nat.zero_add] at t
  rw [Nat.zero_add] at r
  simp only [pre,push_append]
  simp only [← putHeader_append,List.nil_append]
  exact join (join (join (join (join a b) c) (gauge k p q _ o (Nat.zero_lt_of_lt s.isLt))) t) r

theorem labels (x w o : Word) (k n d i : Nat) :
    run (x.length+1) (.labels,mark (x++w) o k x.length n d i) =
      (.back,mark w (push x o) k 0 n d (i+x.length)) := by
  induction x generalizing o i with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show i+x.length.succ = i.succ+x.length by omega,
      show b::x = [b]++x from rfl,push_append]
    apply more
    exact ih (b::o) (i+1)

theorem back (k n d p i : Nat) (w o : Word) :
    run (i+1) (.back,mark w o k p n d i) = (.count,work w o k (p+i) n d) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rw [show p+i.succ = p.succ+i by omega]
    apply more
    exact ih (p+1)

end ATL.Encoding.Listed.Wire.Pull.Project.Model
