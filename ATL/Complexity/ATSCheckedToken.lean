import ATL.Complexity.ATSCheckedFrameRead

/-! The six prefix tokens, their arities and the remaining input.
No index code or coalition bit may be missing. -/
namespace ATL.Complexity.ATSPromise.Syntax
open Encoding
variable {k p : Nat}

inductive Token (k p : Nat) : Word → Nat → Word → Prop
  | atom (i : Fin p) (r : Word) : Token k p (false::false::false::putIndex i r) 0 r
  | neg (r : Word) : Token k p (false::false::true::r) 1 r
  | disj (r : Word) : Token k p (false::true::false::r) 2 r
  | next (c : Vector Bool k) (r : Word) : Token k p (false::true::true::(c.toList ++ r)) 1 r
  | always (c : Vector Bool k) (r : Word) : Token k p (true::false::false::(c.toList ++ r)) 1 r
  | «until» (c : Vector Bool k) (r : Word) : Token k p (true::false::true::(c.toList ++ r)) 2 r

theorem Token.short {w r : Word} {d : Nat} (h : Token k p w d r) : r.length < w.length := by
  cases h <;> simp [putIndex_length] <;> omega

inductive Forest (k p : Nat) : Nat → Word → Prop
  | nil : Forest k p 0 []
  | cons {r : Word} {n : Nat} (f : InputFormula k p) (t : Forest k p n r) :
      Forest k p (n+1) (putTree f r)

theorem empty (w : Word) : Forest k p 0 w ↔ w = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem single (w : Word) : Forest k p 1 w ↔ ∃ f : InputFormula k p, w = putTree f [] := by
  constructor
  · intro h; cases h with | cons f t => cases t; exact ⟨_,rfl⟩
  · rintro ⟨f,rfl⟩; exact .cons f .nil

theorem peel {w : Word} {n : Nat} (h : Forest k p (n+1) w) :
    ∃ d r, Token k p w d r ∧ Forest k p (n+d) r := by
  cases h with
  | cons f t =>
    cases f with
    | atom i => exact ⟨_,_,.atom i _,t⟩
    | neg f => exact ⟨_,_,.neg _,.cons f t⟩
    | disj f g => exact ⟨_,_,.disj _,.cons f (.cons g t)⟩
    | next c f => exact ⟨_,_,.next c _,.cons f t⟩
    | always c f => exact ⟨_,_,.always c _,.cons f t⟩
    | «until» c f g => exact ⟨_,_,.until c _,.cons f (.cons g t)⟩

theorem rebuild {w r : Word} {d n : Nat} (h : Token k p w d r)
    (t : Forest k p (n+d) r) : Forest k p (n+1) w := by
  cases h with
  | atom i => exact .cons (.atom i) t
  | neg => cases t with | cons f u => exact .cons (.neg f) u
  | disj =>
    cases t with
    | cons f u => cases u with | cons g v => exact .cons (.disj f g) v
  | next c => cases t with | cons f u => exact .cons (.next c f) u
  | always c => cases t with | cons f u => exact .cons (.always c f) u
  | «until» c =>
    cases t with
    | cons f u => cases u with | cons g v => exact .cons (.until c f g) v

end ATL.Complexity.ATSPromise.Syntax
