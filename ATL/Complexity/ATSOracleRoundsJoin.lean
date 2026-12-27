import ATL.Complexity.ATSOracleRoundsPath
import ATL.Complexity.ATSReplayWiring

/-! Enter an oracle program after a deterministic stack computation.
The second input is prepared by mirroring a fixed selection of tracks
during the first computation. The joining tick copies no words. -/
namespace ATL.Complexity.ATSStack.Oracle
open Encoding
open Program (mirror route)
variable {Q K R J A : Type} (P : Program Q K A) (D : Table R J A)
  (wire : J → Option K) (O : Word → Bool)

def prep (R : Type) (wire : J → Option K) (x : ATSStack.State Q K A) :
    State (Q ⊕ R) (K ⊕ J) A :=
  ⟨.inl x.control,mirror wire [] x.stacks,[]⟩

def readyFor (s : Stacks K A) : State R J A := ⟨D.start,route wire [] s,[]⟩

def extend (Q : Type) (s : Stacks K A) (y : State R J A) :
    State (Q ⊕ R) (K ⊕ J) A :=
  ⟨.inr y.control,Sum.elim s y.stacks,y.buffer⟩

def adjust (Q K : Type) : OpCode R J A → OpCode (Q ⊕ R) (K ⊕ J) A
  | .ordinary q es bit => .ordinary (.inr q) (Sum.elim (fun _ => .stay) es) bit
  | .ask l r => .ask (.inr l) (.inr r)

def join : Table (Q ⊕ R) (K ⊕ J) A where
  start := .inl P.start
  input := mirror wire none P.input
  answer := Sum.elim (fun _ => none) D.answer
  instruction q c := match q with
    | .inl u =>
      match P.answer u with
      | none =>
        let e := P.instruction u (fun k => c (.inl k))
        .ordinary (.inl e.1) (mirror wire .stay e.2) none
      | some _ => .ordinary (.inr D.start) (fun _ => .stay) none
    | .inr u => adjust Q K (D.instruction u (fun j => c (.inr j)))

theorem join_initial (w : Word) :
    initial (join P D wire) w = prep R wire (P.initial w) := by
  simp only [initial,join,prep,Program.initial]
  congr 1
  funext k
  cases k with
  | inl => rfl
  | inr j =>
    simp only [mirror,route,Sum.elim_inr]
    cases wire j <;> rfl

theorem join_left (x : ATSStack.State Q K A) (h : P.answer x.control = none) :
    tick (join P D wire) O (prep R wire x) = prep R wire (P.tick x) := by
  simp only [tick,join,prep,Sum.elim_inl,deliver,issue,h,respond,Program.tick]
  congr 1
  funext k
  cases k with
  | inl => rfl
  | inr j =>
    simp only [edit,mirror,route,Sum.elim_inr]
    cases wire j <;> rfl

theorem join_enter (x : ATSStack.State Q K A) (yes : P.answer x.control = some true) :
    tick (join P D wire) O (prep R wire x) =
      extend Q x.stacks (readyFor D wire x.stacks) := by
  simp only [tick,join,prep,Sum.elim_inl,deliver,issue,yes,respond]
  rfl

theorem join_right (s : Stacks K A) (y : State R J A) :
    tick (join P D wire) O (extend Q s y) = extend Q s (tick D O y) := by
  simp only [tick,join,extend,Sum.elim_inr]
  cases D.answer y.control with
  | some => rfl
  | none =>
    have e : (fun j => tops (Sum.elim s y.stacks) (.inr j)) = tops y.stacks := rfl
    simp only [deliver,issue,e]
    cases D.instruction y.control (tops y.stacks) with
    | ordinary =>
      simp only [adjust,respond]
      congr 1
      funext k
      cases k <;> rfl
    | ask =>
      simp only [adjust,respond]
      cases O y.buffer <;> rfl

theorem join_first (w : Word) (t : Nat) :
    Path (join P D wire) O (initial (join P D wire) w) t (prep R wire (P.run w t)) := by
  induction t with
  | zero => rw [join_initial]; exact Path.refl _
  | succ t ih =>
    rw [Program.run]
    cases h : P.answer (P.run w t).control with
    | none => exact ih.trans (Path.step (join_left P D wire O _ h))
    | some b =>
      rw [show P.tick (P.run w t) = P.run w t by rw [Program.tick,h]]
      exact ih.mono (Nat.le_succ _)

theorem join_second (s : Stacks K A) (y : State R J A) (t : Nat) :
    runFrom (join P D wire) O (extend Q s y) t = extend Q s (runFrom D O y t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,runFrom,ih,join_right]

theorem join_path (w : Word) (t : Nat) (ok : P.answer (P.run w t).control = some true)
    {u : Nat} {z : State R J A} (tail : Path D O (readyFor D wire (P.run w t).stacks) u z) :
    Path (join P D wire) O (initial (join P D wire) w) (t+1+u)
      (extend Q (P.run w t).stacks z) := by
  refine ((join_first P D wire O w t).trans
    (Path.step (join_enter P D wire O _ ok))).trans ?_
  obtain ⟨j,l,rfl⟩ := tail
  exact ⟨j,l,join_second ..⟩

end ATL.Complexity.ATSStack.Oracle
