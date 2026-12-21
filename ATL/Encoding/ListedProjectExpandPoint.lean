import ATL.Encoding.ListedProjectExpandHeader

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

def mark (w o : Word) (k p u q e d i : Nat) : Deck Word :=
  {base w o k p u q d e with data := Model.mark w [] k p u d i}

theorem point (k p u q e i : Nat) (x w o : Word) :
    run (x.length+1) (.point,mark (x++w) o k p u q e x.length i) =
      (.restore,mark w (push x o) k p u q e 0 (i+x.length)) := by
  induction x generalizing i o with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show i+x.length.succ = i.succ+x.length by omega,
      show b::x = [b]++x from rfl,push_append]
    apply more
    exact ih (i+1) (b::o)

theorem restore (k p u q e i d : Nat) (w o : Word) :
    run (d+1) (.restore,mark w o k p u q e i d) =
      (.split,base w o k p u q (i+d) e) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [show i+d.succ = i.succ+d by omega]
    apply more
    exact ih (i+1)

def pre (k p u q : Nat) (i : Fin u) := putHeader k [] ++
  (putHeader p [] ++ (putHeader u [] ++ (putHeader q [] ++ putIndex i [])))

def headerTime (k p u q : Nat) :=
  k+1 + (p+1) + (u+1) + (q+1) + (Gauge.widthTime q+1) + (Gauge.widthTime u+1) +
    (indexWidth u+1) + (indexWidth u+1)

theorem header (k p u q : Nat) (s : Fin u) (hq : 0 < q) (w : Word) :
    run (headerTime k p u q) (boot (pre k p u q s ++ w)) =
      (.split,base w (push (Model.pre k p u s) []) k p u q (indexWidth u) (indexWidth q)) := by
  let x := putIndex s []
  have h : x.length = indexWidth u := by simp [x,putIndex_length]
  let v := putHeader q (x ++ w)
  have a := players 0 k (putHeader p (putHeader u v)) []
  have b := atoms k 0 p (putHeader u v) (push (putHeader k []) [])
  have c := states k p 0 u v (push (putHeader p []) (push (putHeader k []) []))
  let o := push (putHeader u []) (push (putHeader p []) (push (putHeader k []) []))
  have g := keys k p u 0 q (x ++ w) o
  rw [Nat.zero_add] at a b c g
  have t := point k p u q (indexWidth q) 0 x w o
  have r := restore k p u q (indexWidth q) 0 (indexWidth u) w (push x o)
  rw [h,Nat.zero_add] at t
  rw [Nat.zero_add] at r
  simp only [pre,Model.pre,push_append]
  simp only [← putHeader_append,List.nil_append]
  have z := join (join (join (join a b) c) g) (keyWidth k p u q _ o hq)
  exact join (join (join z (stateWidth k p u q _ _ o (Nat.zero_lt_of_lt s.isLt))) t) r

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
