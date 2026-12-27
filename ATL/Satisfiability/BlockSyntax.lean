import ATL.Satisfiability.BlockWindow

/-! Block coding for the full original grammar, with the original
coalitions retained. Nested universal next tests share the common
prefix of all boundary checks. -/
namespace ATL.Block
variable {A S T : Type} {p : Nat}
abbrev One (A : Type) := Formula A (Fin 1)

def empty : A → Prop := fun _ => False
def bit : One A := .atom 0
def mark : One A := .conj bit (.next empty bit)

def xs (C : A → Prop) (f : One A) : Nat → One A
  | 0 => f
  | i+1 => .next C (xs C f i)

def schedule : Nat → One A
  | 0 => mark
  | i+1 => .conj (.neg mark) (.next empty (schedule i))

def law (d : Nat) : One A := .imp mark (.next empty (schedule d))
def frame (d : Nat) : One A := .conj mark (.always empty (law d))

def width (p : Nat) := 2*p+3
def slot (i : Fin p) := 2*i.val+3

/-- Each recursive output starts with a marker conjunction. In
particular, the right operand of U carries its own guard. A prefix
writer need not detect the end of the left operand. -/
def code : Formula A (Fin p) → One A
  | .atom i => .conj mark (xs empty bit (slot i))
  | .neg f => .conj mark (.neg (code f))
  | .disj f g => .conj mark (.disj (code f) (code g))
  | .next C f => .conj mark (xs C (code f) (width p))
  | .always C f => .conj mark (.always C (.imp mark (code f)))
  | .until C f g => .conj mark (.until C (.imp mark (code f)) (code g))

def translate (f : Formula A (Fin p)) := (frame (2*p+2)).conj (code f)

theorem xs_eq (N : Model A T (Fin 1)) (C : A → Prop) (f : One A) (d : Nat) :
    N.Satisfies (xs C f d) = power N.toGame C (N.Satisfies f) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext t
    rw [xs,N.satisfies_next_iff_cpre,ih,power]

theorem truth (M : Model A S (Fin p)) (N : Model A T (Fin 1))
    {R : S → T → Prop} (a : Sample M.toGame N.toGame (N.Satisfies mark) (2*p+2) R)
    (label : ∀ i, Agree R (fun s => M.label s i) (N.Satisfies (xs empty bit (slot i))))
    (f : Formula A (Fin p)) : Agree R (M.Satisfies f) (N.Satisfies (code f)) := by
  have guard (v : One A) :
      N.Satisfies (.imp mark v) = fun t => N.Satisfies mark t → N.Satisfies v t :=
    funext fun t => propext (N.satisfies_imp ..)
  have wrap (v : One A) (s t) (r : R s t) :
      N.Satisfies (.conj mark v) t ↔ N.Satisfies v t :=
    (N.satisfies_conj ..).trans (and_iff_right (a.hit s t r))
  have guarded (g : Formula A (Fin p)) : N.Satisfies (code g) =
      fun t => N.Satisfies mark t ∧ N.Satisfies (code g) t := by
    funext t
    cases g <;> simp only [code,N.satisfies_conj,and_self_left]
  induction f with
  | atom i =>
    intro s t r
    rw [code,wrap _ s t r]
    exact label i s t r
  | neg f ih =>
    intro s t r
    rw [code,wrap _ s t r]
    exact not_congr (ih s t r)
  | disj f g ih jh =>
    intro s t r
    rw [code,wrap _ s t r]
    exact or_congr (ih s t r) (jh s t r)
  | next C f ih =>
    intro s t r
    rw [M.satisfies_next_iff_cpre,code,wrap _ s t r,xs_eq]
    exact a.next C ih s t r
  | always C f ih =>
    intro s t r
    rw [code,wrap _ s t r]
    change M.safe C (M.Satisfies f) s ↔ N.safe C (N.Satisfies (.imp mark (code f))) t
    rw [guard]
    exact a.always C ih s t r
  | «until» C f g ih jh =>
    intro s t r
    rw [code,wrap _ s t r]
    change M.reachUntil C (M.Satisfies f) (M.Satisfies g) s ↔
      N.reachUntil C (N.Satisfies (.imp mark (code f))) (N.Satisfies (code g)) t
    rw [guard,guarded g]
    exact a.until C ih jh s t r

end ATL.Block
