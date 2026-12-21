import ATL.Encoding.ArrivalTranslation

/-! A streaming test for a unary coordinate. Each index is a pair of
unary stacks. Transfer one mark at a time and remember a decided result
while traversing the rest of the payload. -/
namespace ATL.Encoding.Listed.Forward.Head

structure Query where
  player : Nat
  action : Nat
  usedPlayer : Nat
  usedAction : Nat
  result : Option Bool
  deriving Repr, DecidableEq

def start (a i : Nat) : Query := ⟨a,i,0,0,none⟩

def feed (q : Query) (b : Bool) : Query :=
  match q.result, q.player, q.action, b with
  | some _,_,_,_ => q
  | none,a+1,_,false => { q with player := a, usedPlayer := q.usedPlayer+1 }
  | none,_+1,_,true => q
  | none,0,i,false => { q with result := some (i == 0) }
  | none,0,0,true => { q with result := some false }
  | none,0,i+1,true => { q with action := i, usedAction := q.usedAction+1 }

def answer (q : Query) := q.result.getD false

theorem frozen (w : Word) (a i u v : Nat) (b : Bool) :
    w.foldl feed ⟨a,i,u,v,some b⟩ = ⟨a,i,u,v,some b⟩ := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem compare (w : Word) (i u v : Nat) :
    answer (w.foldl feed ⟨0,i,u,v,none⟩) = (ActionBits.compare i w).1 := by
  induction w generalizing i v with
  | nil => cases i <;> rfl
  | cons b w ih =>
    cases b with
    | false =>
      change answer (w.foldl feed ⟨0,i,u,v,some (i == 0)⟩) = _
      rw [frozen,ActionBits.compare]
      rfl
    | true =>
      cases i with
      | zero =>
        change answer (w.foldl feed ⟨0,0,u,v,some false⟩) = _
        rw [frozen]
        rfl
      | succ i => exact ih i (v+1)

theorem inspect (w : Word) (a i u v : Nat) :
    answer (w.foldl feed ⟨a,i,u,v,none⟩) = (ActionBits.inspect i a w).1 := by
  induction w generalizing a u with
  | nil => cases a <;> rw [ActionBits.inspect] <;> first | exact compare [] i u v | rfl
  | cons b w ih =>
    cases a with
    | zero => rw [ActionBits.inspect]; exact compare _ _ _ _
    | succ a =>
      rw [ActionBits.inspect]
      cases b
      · exact ih a (u+1)
      · exact ih (a+1) u

def home (q : Query) := start (q.player+q.usedPlayer) (q.action+q.usedAction)
def debt (q : Query) := q.usedPlayer + q.usedAction

theorem balance (q : Query) (b : Bool) :
    home (feed q b) = home q ∧ debt (feed q b) ≤ debt q + 1 := by
  unfold feed
  split <;> simp only [home,debt,start,Query.mk.injEq] <;> try omega
  all_goals simp_all <;> omega

theorem account (q : Query) (w : Word) :
    home (w.foldl feed q) = home q ∧ debt (w.foldl feed q) ≤ debt q + w.length := by
  induction w generalizing q with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons b w ih =>
    obtain ⟨h,n⟩ := balance q b
    obtain ⟨g,f⟩ := ih (feed q b)
    rw [List.foldl_cons,List.length_cons]
    exact ⟨g.trans h,by omega⟩

end ATL.Encoding.Listed.Forward.Head
