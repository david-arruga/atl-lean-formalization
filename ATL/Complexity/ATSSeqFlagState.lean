import ATL.Complexity.ATSSeqFlagBuild

/-! State constructors and the three pattern bits are fixed within a
branch. Level and clause coordinates are paid unary computations. -/
namespace ATL.Complexity.ATSRetained.Family.Level
open Encoding ATSSNSAT
variable {X Y : Type} {C : Context X} {D : Context Y} {m n p : X → Nat}

def Shift (C : Context X) (D : Context Y) (ρ : Y → X) : Prop :=
  ∀ {f : X → Word}, Emit C f → Emit D (fun y => f (ρ y))

theorem up (h : Num C n) : Shift C (extend h) Sigma.fst := fun u => lift h u

theorem Shift.num {ρ : Y → X} (h : Shift C D ρ) (a : Num C n) :
    Num D (fun y => n (ρ y)) := h a

theorem Ready.move {g : (x : X) → Instance (m x) (n x) (p x)}
    (a : Ready C g) {ρ : Y → X} (h : Shift C D ρ) :
    Ready D (m:=fun y => m (ρ y)) (n:=fun y => n (ρ y)) (p:=fun y => p (ρ y))
      (fun y => g (ρ y)) := ⟨h a.vars,h a.count,h a.period,h a.data⟩

abbrev Point (n p : X → Nat) := (x : X) → State (n x) (p x)
abbrev Coord (p : X → Nat) := (x : X) → Fin (p x)
abbrev Paid (C : Context X) {p : X → Nat} (r : Coord p) := Num C (fun x => (r x).val)

inductive Named (C : Context X) {n p : X → Nat} : Point n p → Prop
  | neg (r : Coord p) (h : Paid C r) : Named C (fun x => .negative (r x))
  | mid (r : Coord p) (h : Paid C r) : Named C (fun x => .middle (r x))
  | root (r : Coord p) (h : Paid C r) : Named C (fun x => .root (r x))
  | pat (r : Coord p) (j : Coord n) (b : Pattern) (h : Paid C r) (u : Paid C j) :
      Named C (fun x => .pattern (r x) (j x) b)

theorem Named.move {s : Point n p} (a : Named C s) {ρ : Y → X} (h : Shift C D ρ) :
    Named D (n:=fun y => n (ρ y)) (p:=fun y => p (ρ y)) (fun y => s (ρ y)) := by
  cases a with
  | neg r b => exact .neg _ (h b)
  | mid r b => exact .mid _ (h b)
  | root r b => exact .root _ (h b)
  | pat r j b u v => exact .pat _ _ b (h u) (h v)

theorem traverse (hp : Num C p) (hn : Num C n) {f : (x : X) → State (n x) (p x) → Word}
    (step : ∀ {Y : Type} (D : Context Y) (ρ : Y → X), Shift C D ρ →
      ∀ s : Point (fun y => n (ρ y)) (fun y => p (ρ y)), Named D s →
        Emit D (fun y => f (ρ y) (s y))) :
    Emit C (fun x => (states (n x) (p x)).flatMap (f x)) := by
  simp only [states,List.flatMap_assoc]
  apply enumerate hp (f:=fun x r => (block (n x) r).flatMap (f x))
  simp only [block,List.flatMap_cons,List.flatMap_map]
  let r : Coord (fun t : Item p => p t.1) := fun t => t.2
  have a : Paid (extend hp) r := index hp
  apply append (step _ _ (up hp) _ (.neg r a))
  apply append (step _ _ (up hp) _ (.mid r a))
  have count : Num (extend hp) (fun t => n t.1) := up hp hn
  apply statesPass count (f:=fun t s => f t.1 (atLevel t.2 s))
  · exact step _ _ (up hp) _ (.root r a)
  · intro b
    have e : Shift C (extend count) (fun t => t.1.1) := fun h => up count (up hp h)
    exact step _ _ e (fun t => .pattern t.1.2 t.2 b) (.pat _ _ b (up count a) (index count))

end ATL.Complexity.ATSRetained.Family.Level
