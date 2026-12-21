import ATL.Encoding.ListedProjectExpandCubic

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

/-! Serial composition with a fixed tape permutation. Both banks
start blank. The only inter-bank operation changes the roles of the
first output and the second source tape, including their heads. -/
namespace Full

structure Machine where
  active : Bool
  front : Gate.System 1 0
  back : System

def start (w : Word) : Machine := ⟨false,Gate.source w,install (boot [])⟩

def swap (g : Gate.System 1 0) (s : System) : Machine :=
  ⟨true,{g with back := Gate.replace g.back s.tapes.field},
    {s with tapes := {s.tapes with field := g.back.work.input}}⟩

def tick (m : Machine) : Machine :=
  if m.active then {m with back := pulse m.back}
  else if (Gate.answer m.front).isSome then swap m.front m.back
  else {m with front := Gate.tick Gate.reader m.front}

def halt (m : Machine) := m.active && halted m.back.phase

def execute : Nat → Machine → Machine
  | 0,m => m
  | n+1,m => execute n (tick m)

theorem later (m : Machine) (n t : Nat) :
    execute (n+t) m = execute t (execute n m) := by
  induction n generalizing m with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,execute,execute,ih]

theorem front (a : Gate.System 1 0) (b : System) (n : Nat)
    (live : ∀ i, i < n → Gate.answer (Gate.run Gate.reader i a) = none) :
    execute n ⟨false,a,b⟩ = ⟨false,Gate.run Gate.reader n a,b⟩ := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have e : Gate.answer a = none := live 0 (Nat.zero_lt_succ n)
    rw [execute,show tick ⟨false,a,b⟩ = ⟨false,Gate.tick Gate.reader a,b⟩ by simp [tick,e]]
    exact ih _ (fun i h => live (i+1) (Nat.succ_lt_succ h))

theorem back (a : Gate.System 1 0) (b : System) (n : Nat) :
    execute n ⟨true,a,b⟩ = ⟨true,a,after n b⟩ := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih _

def duration (g : Bare.Game) := Gate.time (Bare.attach g)+1+2*time (Bare.table g)

theorem launch (g : Bare.Game) (n : Nat) :
    let a := start (Bare.bits g)
    let t := Gate.time (Bare.attach g)
    let x := execute (t+1+n) a
    x.active = true ∧ x.back = after n (install (boot (Bare.encode (Bare.table g)))) := by
  obtain ⟨last,live,out,_⟩ := Bare.comparison g
  dsimp only [start]
  rw [later _ (_+1),later _ _ 1,front _ _ _ live]
  simp only [execute,tick,last,Bool.false_eq_true,if_false,Option.isSome_some,if_true,
    swap,out,back]
  exact ⟨trivial,rfl⟩

theorem first (g : Bare.Game) :
    let a := start (Bare.bits g)
    let t := duration g
    halt (execute t a) = true ∧
    (∀ n, n < t → halt (execute n a) = false) ∧
    (execute t a).back.work.input = Physical.place (result (Bare.table g)).reverse := by
  intro a t
  let d := Bare.table g
  let j := Gate.time (Bare.attach g)
  obtain ⟨h,e⟩ := physical d
  obtain ⟨act,b⟩ := launch g (2*time d)
  rw [h] at b
  refine ⟨?_,?_,?_⟩
  · unfold halt t duration a
    rw [act,b]
    rfl
  · intro n lt
    by_cases c : n ≤ j
    · have live := (Bare.comparison g).2.1
      unfold halt a start
      rw [front _ _ n (fun i hi => live i (Nat.lt_of_lt_of_le hi c))]
      rfl
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n by omega)
      obtain ⟨f,u⟩ := launch g i
      unfold halt a
      rw [f,u]
      have l : i < 2*time d := by unfold t duration at lt; unfold j d at *; omega
      exact Bool.eq_false_iff.mpr (mt (e i).mp (Nat.not_le_of_lt l))
  · unfold t duration a
    rw [b]
    simp only [d,install,final,reader,deck,inbox,Feed.map,push,List.append_nil]

end Full

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
