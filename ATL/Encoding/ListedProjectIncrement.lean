import ATL.Encoding.ListedProjectDriver

namespace ATL.Encoding.Listed.Wire.Pull.Project.Batch
open Forward Header
variable {k p q : Nat}

theorem carry (s : Store) (u l w z : Word) :
    drive (2*(inc u).2) (atPC .carry {s with digits := u,low := l} w z) =
      atPC .returns {s with digits := (inc u).1,low := l} w z := by
  induction u generalizing l with
  | nil => rfl
  | cons b u ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [inc,Nat.mul_succ]
      apply more
      exact join (ih (false::l)) (t := 1) rfl

theorem increment (s : Store) (u w z : Word) :
    drive (2*(inc u).2+1) (atPC .carry {s with digits := u,low := []} w z) =
      atPC (.transfer .load) {s with digits := (inc u).1,low := []} w z :=
  join (carry s u [] w z) rfl

def countTime (i : Nat) := 2*i+2*(build i).visits


def additions (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 2*(inc (build i).digits).2+1 + additions (i+1) n + 1

theorem addition_time (i n : Nat) :
    countTime i + additions i n = countTime (i+n) + 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e : countTime (i+1) = countTime i + 2*(inc (build i).digits).2 + 2 := by
      simp only [countTime,build,Header.advance]; omega
    rw [additions,show i+n.succ = i+1+n by omega]
    have := ih (i+1)
    omega

theorem increase (s : Store) (i n : Nat) (w : Word) (j : Nat) :
    drive (additions i n)
        (atPC (.transfer .load) {s with digits := (build i).digits,low := [],actions := []}
          (putHeader n w) (marks (n+1+j))) =
        atPC (.transfer .field) {s with digits := (build (i+n)).digits,low := [],actions := []}
          w (marks j) := by
  induction n generalizing i with
  | zero => rw [show 0+1+j = j+1 by omega]; rfl
  | succ n ih =>
    rw [additions,show i+n.succ = i+1+n by omega,show n.succ+1+j = (n+1+j)+1 by omega]
    apply more
    exact join (increment {s with actions := []} (build i).digits (putHeader n w)
      (marks (n+1+j))) (ih (i+1))

end ATL.Encoding.Listed.Wire.Pull.Project.Batch
