import ATL.Complexity.ATSPrintIndexChain

/-! Emit and restore a unary dimension. Insert the zero terminator
first and push one bit for each unary input mark. -/
namespace ATL.Complexity.ATSPrintIndex.Header
open Encoding ATSStack Join

inductive Label where | start | send | back | done
inductive Pin where | count | scratch | out
  deriving DecidableEq

instance : Listing Label where
  data := [.start,.send,.back,.done]
  mem i := by cases i <;> simp
instance : Listing Pin where
  data := [.count,.scratch,.out]
  mem i := by cases i <;> simp

private def action (q : Label) (c u w : Op Bool) : Label × Edits Pin Bool :=
  (q,fun | .count => c | .scratch => u | .out => w)

def printer : Program Label Pin Bool where
  start := .start
  answer := fun | .done => some true | _ => none
  instruction q t :=
    match q with
    | .start => action .send .stay .stay (.push false)
    | .send =>
      if (t .count).isSome then action .send .pop (.push true) (.push true)
      else action .back .stay .stay .stay
    | .back =>
      if (t .scratch).isSome then action .back (.push true) .pop .stay
      else action .done .stay .stay .stay
    | .done => action .done .stay .stay .stay
  input := fun _ => none

def bank (n : Nat) : Stacks Pin Bool := fun | .count => unary n | _ => []

abbrev Point := State Label Pin Bool

def pos (q : Label) (n i : Nat) (w : Word) : Point :=
  ⟨q,fun | .count => unary n | .scratch => unary i | .out => w⟩

theorem single {x y : Point} (c : (printer.tick x).control = y.control)
    (s : ∀ i, (printer.tick x).stacks i = y.stacks i) : printer.Path x 1 y := by
  apply Program.Path.step
  generalize printer.tick x = a at *
  cases a; cases y
  exact State.mk.injEq .. |>.mpr ⟨c,funext s⟩

theorem send (n i : Nat) (w : Word) :
    printer.Path (pos .send n i w) (n+1) (pos .back 0 (n+i) (unary n ++ w)) := by
  induction n generalizing i w with
  | zero =>
    rw [Nat.zero_add i]
    exact single rfl (by intro j; cases j <;> rfl)
  | succ n ih =>
    have p : printer.Path (pos .send (n+1) i w) 1 (pos .send n (i+1) (true :: w)) :=
      single rfl (by intro j; cases j <;> rfl)
    have e : unary (n+1) ++ w = unary n ++ (true :: w) := by
      unfold unary
      rw [← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [e,show n.succ+i = n+(i+1) by omega]
    exact (p.trans (ih _ _)).mono (by omega)

theorem back (n i : Nat) (w : Word) :
    printer.Path (pos .back n i w) (i+1) (pos .done (n+i) 0 w) := by
  induction i generalizing n with
  | zero => exact single rfl (by intro j; cases j <;> rfl)
  | succ i ih =>
    have p : printer.Path (pos .back n (i+1) w) 1 (pos .back (n+1) i w) :=
      single rfl (by intro j; cases j <;> rfl)
    rw [show n+i.succ = n+1+i by omega]
    exact (p.trans (ih _)).mono (by omega)

theorem cell (q : Label) (n : Nat) (w : Word) :
    (⟨q,Join.set .out (bank n) w⟩ : Point) = pos q n 0 w := by
  apply congrArg (State.mk _)
  funext k; cases k <;> rfl

theorem write (n : Nat) : Push printer .out (bank n) (putHeader n []) (2*n+3) := by
  intro t
  refine ⟨.done,rfl,?_⟩
  have p : printer.Path (pos .start n 0 t) 1 (pos .send n 0 (false :: t)) :=
    single rfl (by intro j; cases j <;> rfl)
  have e : ∀ i, putHeader i [] = unary i ++ [false] := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [putHeader,ih]; rfl
  rw [cell,cell,e,List.append_assoc,List.singleton_append]
  have b := back 0 n (unary n ++ (false :: t))
  rw [Nat.zero_add n] at b
  exact ((p.trans (send n 0 _)).trans b).mono (by omega)

end ATL.Complexity.ATSPrintIndex.Header
