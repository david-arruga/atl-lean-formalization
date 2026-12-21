import ATL.Encoding.ArrivalHeadProbe

/-! A menu controller driven by unary menu headers. It runs the
cache scanner until completion for each action. All counters are unary
and each transition transfers at most one mark per stack. -/
namespace ATL.Encoding.Listed.Forward.MenuControl

structure Job where
  input : Word
  pending : Nat
  cache : Word
  width : Nat
  player : Nat
  action : Nat
  deriving Repr, DecidableEq

inductive State where
  | readMenu (input cache : Word) (w a n : Nat) (output : Word)
  | ask (j : Job) (output : Word)
  | invoke (input : Word) (n : Nat) (inner : Head.State) (output : Word)
  | turn (j : Job) (n : Nat) (src dst output : Word)
  | hitCount (j : Job) (n : Nat) (src output : Word)
  | putTags (j : Job) (src output : Word)
  | done (cache : Word) (width players : Nat) (output : Word)
  deriving Repr, DecidableEq

open State

def step : State → State
  | readMenu [] c w a _ o => done c w a o
  | readMenu (true::s) c w a n o => readMenu s c w a (n+1) (true::o)
  | readMenu (false::s) c w a n o => ask ⟨s,n,c,w,a,0⟩ (false::o)
  | ask ⟨s,n+1,c,w,a,i⟩ o => invoke s n (Head.init a i w c Head.empty) o
  | ask ⟨s,0,c,w,a,i+1⟩ o => ask ⟨s,0,c,w,a,i⟩ o
  | ask ⟨s,0,c,w,a,0⟩ o => readMenu s c w (a+1) 0 o
  | invoke s n (.done c q w y) o =>
    turn ⟨s,n,c,w,q.player,q.action⟩ y.hits y.bits [] o
  | invoke s n x o => invoke s n (Head.step x) o
  | turn j n (b::s) d o => turn j n s (b::d) o
  | turn j n [] d o => hitCount j n d o
  | hitCount j (n+1) s o => hitCount j n s (true::o)
  | hitCount j 0 s o => putTags j s (false::o)
  | putTags j (b::s) o => putTags j s (b::o)
  | putTags j [] o => ask { j with action := j.action+1 } o
  | done c w a o => done c w a o

def run : Nat → State → State
  | 0,x => x
  | n+1,x => run n (step x)

theorem add (m n : Nat) (x : State) : run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,run,ih]

theorem embed (s o : Word) (n k : Nat) (x : Head.State)
    (h : ∀ t < k, Head.finished (Head.run t x) ≠ true) :
    run k (invoke s n x o) = invoke s n (Head.run k x) o := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have e : step (invoke s n x o) = invoke s n (Head.step x) o := by
      have ne := h 0 (Nat.succ_pos _)
      cases x <;> first | rfl | exact False.elim (ne rfl)
    rw [run,e,Head.run]
    exact ih _ (fun t ht => h (t+1) (Nat.succ_lt_succ ht))

end ATL.Encoding.Listed.Forward.MenuControl
