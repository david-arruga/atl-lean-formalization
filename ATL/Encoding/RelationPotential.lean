import ATL.Encoding.RelationHalt

namespace ATL.Encoding.Listed.Relation.Reader
open Wire.Pull.Header

/-- Credit at return from an index, excluding the bound digits. -/
def base : Return → Nat
  | .point s => 5+5*s.rows
  | .member s i _ m => 9+5*s.rows+i+3*m

/-- Outstanding non-input work. Every row pays five dispatch steps.
A membership pays the three dispatches around the digit comparison.
A one digit in the growing binary register funds its future carry. -/
def credit : PC → Nat
  | .players .. | .atoms .. | .eof => 1
  | .states _ q => 1+12*q
  | .build _ n q d => 11+12*n+5*q+2*d.length+2*ones d
  | .carry _ n q d z => 17+12*n+5*q+2*d.length+2*ones d+3*z
  | .unwind _ n q d z => 12+12*n+5*q+2*d.length+2*ones d+3*z
  | .turn s d v => 8+5*s.rows+2*d.length+v.length
  | .index r d a _ => base r+2+d.length+2*a.length
  | .compare r d a _ _ => base r+1+d.length+2*a.length
  | .rows s d => 5+5*s.rows+d.length
  | .labels s d i => 9+5*s.rows+d.length+i
  | .restore s d i => 8+5*s.rows+d.length+i
  | .menus s d i => 7+5*s.rows+d.length+i
  | .menu s d i _ => 5+5*s.rows+d.length+i
  | .proposals s d i _ => 8+5*s.rows+d.length+i
  | .proposal s d i _ m => 7+5*s.rows+d.length+i+3*m
  | .members s d i _ m => 9+5*s.rows+d.length+i+3*m
  | .reset s d i => 6+5*s.rows+d.length+i
  | .clear _ d => 4+d.length
  | .mask _ _ i => 3+i
  | .rewind _ _ i => 2+i
  | .done => 0

def due : Op → Nat
  | .fail => 1
  | .stay q => credit q + 1
  | .take _ q => credit q + 1 - 13

theorem resume (r : Return) (d : Word) : credit (resumeAt r d) = base r + d.length := by
  cases r <;> simp only [credit,base,resumeAt] <;> omega

set_option maxHeartbeats 1500000 in
theorem pays (p : PC) (x : Option Bool) (h : p ≠ .done) : due (rule p x) ≤ credit p := by
  cases p
  case' done => contradiction
  case' players f k => cases x; case' some b => cases b <;> cases f
  case' atoms => cases x; case' some b => cases b
  case' states e n => cases x; case' some b => cases b <;> cases n
  case' build e n q d => cases n
  case' carry e n q d z => cases d; case' cons b t => cases b
  case' unwind e n q d z => cases z
  case' turn s d v => cases d
  case' index r d a u => cases d <;> cases x
  case' compare r d a u b => cases a <;> cases u <;> cases b <;> cases r
  case' rows s d => obtain ⟨e,n⟩ := s; cases n
  case' labels s d i => obtain ⟨⟨a,k,m⟩,j⟩ := s; cases m <;> cases x
  case' restore s d i => obtain ⟨⟨a,k,m⟩,j⟩ := s; cases i
  case' menus s d i => obtain ⟨⟨a,k,m⟩,j⟩ := s; cases k
  case' menu => cases x; case' some b => cases b
  case' proposals s d i n => cases n
  case' proposal => cases x; case' some b => cases b
  case' members s d i n m => cases m
  case' reset s d i => obtain ⟨⟨a,k,m⟩,j⟩ := s; cases i
  case' clear e d => obtain ⟨a,k,m⟩ := e; cases a <;> cases d
  case' mask k p i => cases k <;> cases x
  case' rewind k p i => cases i
  all_goals
    simp only [rule]
    try split
    all_goals simp only [resumeAt,credit,due,base,List.length_cons,List.length_nil,ones,
      Bool.toNat_false,Bool.toNat_true,pad_length]
    all_goals omega

def rank : State → Nat
  | none => 0
  | some (p,w,_) => 13*w.length+credit p

theorem decrease (s : State) (h : halted s = false) : rank (tick s) < rank s := by
  rcases s with _ | ⟨p,w,o⟩
  · contradiction
  have a := pays p w.head? (by intro e; subst p; contradiction)
  have pos : 0 < credit p := by
    cases p <;> simp only [credit] <;> first | contradiction | omega
  rw [tick]
  cases e : rule p w.head? with
  | fail => simp only [rank]; omega
  | stay q =>
    rw [e,due] at a
    simp only [atPC,rank]; omega
  | take port q =>
    rw [e,due] at a
    cases w <;> simp only [atPC,rank,List.length_cons,List.length_nil] <;> omega

end ATL.Encoding.Listed.Relation.Reader
