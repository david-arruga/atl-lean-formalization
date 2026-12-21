import ATL.Encoding.RelationStep

namespace ATL.Encoding.Listed.Relation.Reader.Serial
open Forward.Stack

def run : Nat → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem runs (g : Bank Word) (s : State) (n : Nat) :
    ∃ h, run n (pack g s) = pack h (drive n s) := by
  induction n generalizing g s with
  | zero => exact ⟨g,rfl⟩
  | succ n ih =>
    have t : step (pack g s) = pack (step (pack g s)).data (tick s) := simulate g s
    rw [run,t,drive]
    exact ih ..

def stop : Mode → Bool
  | .bad | .done => true
  | _ => false

def result (c : Config) : Option Logs :=
  if c.pc == .done then some ⟨c.data.left,c.data.out,c.data.right⟩ else none

theorem observation (g : Bank Word) (s : State) : stop (pack g s).pc = halted s := by
  rcases s with _ | ⟨p,w,o⟩
  · rfl
  cases p <;> try rfl
  case index r _ _ _ => cases r <;> rfl
  case compare r _ _ _ _ => cases r <;> rfl

theorem result_eq (g : Bank Word) (K : Nat) (w : Word) :
    result (pack g (wanted K w)) = read K w := by
  rw [Reader.read,deadline]
  unfold wanted
  cases (decode w).filter _ <;> rfl

def start (K : Nat) (w : Word) := pack (uniform []) (boot K w)

structure FirstStop (c : Config) (n : Nat) (l : Option Logs) : Prop where
  finish : stop (run n c).pc
  output : result (run n c) = l
  live : ∀ i, i < n → stop (run i c).pc = false

theorem bound (K : Nat) (w : Word) :
    ∃ n, n ≤ 13*w.length+1 ∧ FirstStop (start K w) n (read K w) := by
  obtain ⟨n,h,e,t,f⟩ := linear K w
  obtain ⟨g,j⟩ := runs (uniform []) (boot K w) n
  unfold start
  refine ⟨n,h,?_,?_,?_⟩
  · rw [j,e,observation]; exact t
  · rw [j,e,result_eq]
  intro i hi
  obtain ⟨g,u⟩ := runs (uniform []) (boot K w) i
  rw [u,observation,f i hi]

end ATL.Encoding.Listed.Relation.Reader.Serial
