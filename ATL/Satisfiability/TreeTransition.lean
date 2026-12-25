import ATL.Completeness.Branching
import ATL.Model.FiniteClock

/-! Signed transitions for the alternating tree automaton of GvD06 §5.
An obligation carries a polarity (true for refutation) and a subformula.
Positive Boolean functions are presented by their monotone satisfaction
predicates. A set of obligations need not be functional in the direction. -/
namespace ATL.TreeAutomaton
variable {n k p : Nat}
abbrev Form (n p : Nat) := Formula (Fin n) (Fin p)
abbrev Dir (n k : Nat) := Fin (k ^ n)
abbrev Addr (n k : Nat) := List (Dir n k)
abbrev Letter (p : Nat) := Fin p → Prop
abbrev Tree (n k p : Nat) := Addr n k → Letter p
abbrev Requests (n k p : Nat) := Dir n k → Bool → Form n p → Prop

def parts (f : Form n p) : List (Form n p) :=
  f :: match f with
  | .atom _ => []
  | .neg g | .next _ g | .always _ g => parts g
  | .disj g h | .until _ g h => parts g ++ parts h

theorem length_parts (f : Form n p) : (parts f).length = f.nodeCount := by
  induction f <;> simp_all [parts, Formula.nodeCount, Nat.add_comm]

theorem self_mem (f : Form n p) : f ∈ parts f := by rw [parts.eq_def]; exact .head _

def invariant : Bool → Form n p → Prop
  | false, .always .. | true, .until .. => True
  | _, _ => False

theorem opposite {b : Bool} {f : Form n p} (h : invariant b f) : ¬ invariant (!b) f := by
  cases b <;> cases f <;> simp_all [invariant]

/-- Proposal followed by all legal completions, or the dual challenge. -/
def modal (A : Fin n → Prop) (b : Bool) (R : Dir n k → Prop) : Prop :=
  let Move := (a : Fin n) → A a → Fin k
  let ok := fun (m : Move) (j : Fin n → Fin k) => ∀ a h, j a = m a h
  if b then ∀ m : Move, ∃ j, ok m j ∧ R (MoveTable.childIndex j)
  else ∃ m : Move, ∀ j, ok m j → R (MoveTable.childIndex j)

def delta (l : Letter p) (R : Requests n k p) : Bool → Form n p → Prop
  | b, .atom a => if b then ¬ l a else l a
  | b, .neg f => delta l R (!b) f
  | false, .disj f g => delta l R false f ∨ delta l R false g
  | true, .disj f g => delta l R true f ∧ delta l R true g
  | b, .next A f => modal A b (fun d => R d b f)
  | false, .always A f =>
    delta l R false f ∧ modal A false (fun d => R d false (.always A f))
  | true, .always A f =>
    delta l R true f ∨ modal A true (fun d => R d true (.always A f))
  | false, .until A f g =>
    delta l R false g ∨ (delta l R false f ∧ modal A false (fun d => R d false (.until A f g)))
  | true, .until A f g =>
    delta l R true g ∧ (delta l R true f ∨ modal A true (fun d => R d true (.until A f g)))

theorem modal_mono {A : Fin n → Prop} {b : Bool} {R T : Dir n k → Prop}
    (h : ∀ d, R d → T d) : modal A b R → modal A b T := by
  cases b
  · rintro ⟨m, w⟩
    exact ⟨m, fun j e => h _ (w j e)⟩
  · intro w m
    obtain ⟨j, e, r⟩ := w m
    exact ⟨j, e, h _ r⟩

/-- Only signed subformulas matter. This gives positivity and finite support. -/
theorem delta_mono {l : Letter p} {R T : Requests n k p} {b : Bool} {f : Form n p}
    (h : ∀ d c g, g ∈ parts f → R d c g → T d c g) : delta l R b f → delta l T b f := by
  induction f generalizing b with
  | atom a => exact id
  | neg g ih =>
    rw [delta, delta]
    exact ih fun d c x hx => h d c x (by rw [parts]; exact .tail _ hx)
  | next A g =>
    rw [delta, delta]
    exact modal_mono fun d => h d b g (by rw [parts]; exact .tail _ (self_mem g))
  | disj f g ih jh | «until» A f g ih jh =>
    have left := fun c => @ih c (fun d e x hx => h d e x (by
      rw [parts]; exact .tail _ (List.mem_append_left _ hx)))
    have right := fun c => @jh c (fun d e x hx => h d e x (by
      rw [parts]; exact .tail _ (List.mem_append_right _ hx)))
    first
    | cases b
      · exact Or.imp (left false) (right false)
      · exact And.imp (left true) (right true)
    | cases b
      · exact Or.imp (right false) (And.imp (left false)
          (modal_mono fun d => h d false _ (self_mem _)))
      · exact And.imp (right true) (Or.imp (left true)
          (modal_mono fun d => h d true _ (self_mem _)))
  | always A g ih =>
    have child := fun c => @ih c (fun d e x hx => h d e x (by rw [parts]; exact .tail _ hx))
    cases b
    · exact And.imp (child false) (modal_mono fun d => h d false _ (self_mem _))
    · exact Or.imp (child true) (modal_mono fun d => h d true _ (self_mem _))

private theorem modal_meet {A : Fin n → Prop} {R T : Dir n k → Prop}
    (h : modal A false R) (i : modal A true T) : ∃ d, R d ∧ T d := by
  obtain ⟨m, win⟩ := h
  obtain ⟨j, e, t⟩ := i m
  exact ⟨_, win j e, t⟩

/-- Opposite transitions at one letter must issue conflicting obligations
on one and the same direction. -/
theorem clash {l : Letter p} {R T : Requests n k p} {b : Bool} {f : Form n p}
    (h : delta l R b f) (i : delta l T (!b) f) : ∃ d c g, R d c g ∧ T d (!c) g := by
  have meet (A : Fin n → Prop) (c : Bool) (g : Form n p)
      (u : modal A c (fun d => R d c g)) (v : modal A (!c) (fun d => T d (!c) g)) :
      ∃ d e z, R d e z ∧ T d (!e) z := by
    cases c
    · obtain ⟨d, a, b⟩ := modal_meet u v
      exact ⟨d, false, g, a, b⟩
    · obtain ⟨d, a, b⟩ := modal_meet v u
      exact ⟨d, true, g, b, a⟩
  induction f generalizing b with
  | atom a => cases b <;> simp [delta] at h i <;> contradiction
  | neg f ih => exact ih (b := !b) h i
  | next A g => exact meet A b g h i
  | disj f g ih jh =>
    cases b
    · exact Or.elim h (fun x => ih x i.1) (fun x => jh x i.2)
    · exact Or.elim i (ih h.1) (jh h.2)
  | always A f ih =>
    cases b
    · exact Or.elim i (ih h.1) (meet A false _ h.2)
    · exact Or.elim h (fun x => ih x i.1) (fun x => meet A true _ x i.2)
  | «until» A f g ih jh =>
    cases b
    · rcases h with hit | ⟨guard, step⟩
      · exact jh hit i.1
      · exact Or.elim i.2 (ih guard) (meet A false _ step)
    · rcases i with hit | ⟨guard, step⟩
      · exact jh h.1 hit
      · exact Or.elim h.2 (fun x => ih x guard) (fun x => meet A true _ x step)

end ATL.TreeAutomaton
