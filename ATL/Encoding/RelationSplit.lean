import ATL.Encoding.RelationValidation
import ATL.Encoding.RelationPhysical

namespace ATL.Encoding.Listed.Relation.Validation.Split
open Forward.Stack Forward.Physical

inductive Mode where
  | left | right | players | atoms | merge | ready
  deriving Repr, DecidableEq

def rule (p : Mode) (s : Bank Cell) : Mode × Bank Forward.Stack.Op :=
  match p with
  | .left => match s.left with
    | none => (.right,idle)
    | some b => (p,{idle with left := .pop,menu := .push b})
  | .right => match s.right with
    | none => (.players,idle)
    | some b => (p,{idle with right := .pop,bits := .push b})
  | .players | .atoms => match s.menu with
    | none => (.ready,idle)
    | some b => (if b then p else if p == .players then .atoms else .merge,
        {idle with menu := .pop,pending := .push b})
  | .merge => match s.pending with
    | none => (.ready,idle)
    | some b => (p,{idle with pending := .pop,menu := .push b,bits := .push b})
  | .ready => (p,idle)

abbrev State := Mode × Bank Word

def step (s : State) : State :=
  let c := rule s.1 (Forward.Stack.top s.2)
  (c.1,applyOps s.2 c.2)

def run : Nat → State → State
  | 0,s => s
  | n+1,s => run n (step s)

theorem add (n m : Nat) (s : State) : run (n+m) s = run m (run n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,run,run,ih]

theorem join {s u v : State} {n m : Nat} (a : run n s = u) (b : run m u = v) :
    run (n+m) s = v := by rw [add,a,b]

def bank (mask l r x y h : Word) : Bank Word :=
  {uniform [] with left := l,right := r,menu := x,bits := y,pending := h,out := mask}

variable (m : Word)

theorem left (u v r : Word) :
    run (u.length+1) (.left,bank m u r v [] []) =
      (.right,bank m [] r (u.reverse ++ v) [] []) := by
  induction u generalizing v with
  | nil => rfl
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::v)

theorem right (u v x : Word) :
    run (u.length+1) (.right,bank m [] u x v []) =
      (.players,bank m [] [] x (u.reverse ++ v) []) := by
  induction u generalizing v with
  | nil => rfl
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::v)

theorem header (p : Mode) (hp : p = .players ∨ p = .atoms) (n : Nat) (u v h : Word) :
    run (n+1) (p,bank m [] [] (putHeader n u) v h) =
      (if p == .players then .atoms else .merge,
        bank m [] [] u v ((putHeader n []).reverse ++ h)) := by
  induction n generalizing h with
  | zero => rcases hp with rfl|rfl <;> rfl
  | succ n ih =>
    rw [putHeader,putHeader,List.reverse_cons,List.append_assoc]
    rcases hp with rfl|rfl <;> exact ih (true::h)

theorem merge (u v h : Word) :
    run (h.length+1) (.merge,bank m [] [] u v h) =
      (.ready,bank m [] [] (h.reverse ++ u) (h.reverse ++ v) []) := by
  induction h generalizing u v with
  | nil => rfl
  | cons b h ih =>
    rw [List.reverse_cons,List.append_assoc,List.append_assoc]
    exact ih (b::u) (b::v)

def boot (l : Reader.Logs) : State := (.left,bank l.mask l.left l.right [] [] [])

def finish (z : Instance) : State :=
  (.ready,bank z.mask.toList.reverse [] [] (Wire.Pull.Project.Model.source (source (lhs z)))
    (Wire.Pull.Project.Model.source (source (rhs z))) [])

def cost (z : Instance) :=
  (Wire.Pull.Project.Model.source (source (lhs z))).length+1 + ((bodyBits (rhs z)).length+1) +
    (z.left.players.val+1) + (z.left.atoms.val+1) +
      ((signature z.left.players z.left.atoms).length+1)

theorem splitRun (z : Instance) :
    run (cost z) (boot (Reader.stackImage z)) = finish z := by
  let k := z.left.players
  let p := z.left.atoms
  let u := bodyBits (lhs z)
  let v := bodyBits (rhs z)
  let l := Wire.Pull.Project.Model.source (source (lhs z))
  let m := z.mask.toList.reverse
  have a := left m l.reverse [] v.reverse
  have b := right m v.reverse [] l
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at a b
  have c := header m .players (.inl rfl) k.val (putHeader p.val u) v []
  have d := header m .atoms (.inr rfl) p.val u v (putHeader k.val []).reverse
  rw [List.append_nil] at c
  have e := merge m u v (signature k p).reverse
  rw [List.length_reverse,List.reverse_reverse] at e
  have eq : l = putHeader k.val (putHeader p.val u) := by
    unfold l
    rw [separate,signature,List.append_assoc]
    simp only [Field.positive,Block.positive,← putHeader_append,List.nil_append]
    rfl
  have j := join a b
  rw [← eq] at c
  have t := join (join j c) d
  rw [show (putHeader p.val []).reverse ++ (putHeader k.val []).reverse =
    (signature k p).reverse from (List.reverse_append ..).symm] at t
  unfold finish
  rw [separate,separate]
  exact join t e

theorem cost_le (z : Instance) : cost z ≤ 3*(pair.bits z).length+3 := by
  unfold cost
  rw [pairLayout,separate,signature]
  simp only [List.length_append,Field.positive,Block.positive,putHeader_length]
  omega

end ATL.Encoding.Listed.Relation.Validation.Split
