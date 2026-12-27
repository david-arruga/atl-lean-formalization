import ATL.Complexity.ATSPromisePre

/-! Read any unary header on the promised layout. Both the exact
counter and the entire remaining input are available. -/
namespace ATL.Complexity.ATSPromise.Header
open Encoding ATSStack ATSRetained.Family
open ATSPrintIndex (unary)

def table : Program Bool Bool Bool where
  start := false
  input _ := none
  answer q := if q then some true else none
  instruction _ c :=
    if c false == some true then (false,fun i => if i then .push true else .pop)
    else (true,fun i => if i then .stay else .pop)

def pos (q : Bool) (x : Word) (i : Nat) : State Bool Bool Bool :=
  ⟨q,fun b => if b then unary i else x⟩

theorem path (n i : Nat) (w : Word) :
    table.Path (pos false (putHeader n w) i) (n+1) (pos true w (i+n)) := by
  induction n generalizing i with
  | zero => exact .step (congrArg (State.mk true) (by funext b; cases b <;> rfl))
  | succ n ih =>
    have step : table.Path (pos false (putHeader (n+1) w) i) 1
        (pos false (putHeader n w) (i+1)) :=
      .step (congrArg (State.mk false) (by funext b; cases b <;> rfl))
    rw [show i+n.succ = i+1+n by omega]
    exact (step.trans (ih _)).mono (by omega)

theorem read {X : Type} {C : Context X} {n : X → Nat} {w : X → Word}
    (h : Emit C (fun x => putHeader (n x) (w x))) : Num C n ∧ Emit C w := by
  have a (k : Bool) : Emit C (fun x => (pos true (w x) (n x)).stacks k) := by
    apply h.pass table ATSRetained.turnSource k 1 1
    intro x l fit
    have e : table.enter ATSRetained.turnSource (fun _ : Unit => putHeader (n x) (w x)) =
        pos false (putHeader (n x) (w x)) 0 := by
      unfold Program.enter pos
      congr 1
      funext i
      cases i <;> rfl
    have t : (putHeader (n x) (w x)).length ≤ l := fit ()
    rw [putHeader_length] at t
    have p := path (n x) 0 (w x)
    rw [Nat.zero_add] at p
    rw [e,Nat.one_mul,Nat.pow_one]
    exact ⟨_,p.mono (by omega),rfl,rfl⟩
  exact ⟨a true,a false⟩

end ATL.Complexity.ATSPromise.Header
