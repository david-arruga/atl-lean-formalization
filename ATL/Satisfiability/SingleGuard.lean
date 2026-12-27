import ATL.Satisfiability.SingleVocabulary

/-! A diagnostic for a possible direct adaptation of RS19 §5 to
classical ATL. A marker which requires a reachable permanent negative
region cannot also hold at every reachable state, if witnessing the
marker requires a positive successor. No assumptions on gadget shape,
action counts or disjointness of gadgets are necessary. -/
namespace ATL.SingleArena.Guard
open Block.Paper
variable {k : Nat} {S A : Type}

def empty : Fin k → Prop := fun _ => False
def grand : Fin k → Prop := fun _ => True
abbrev F (k : Nat) := Expr (Fin k) (Fin 1)

def neg (f : F k) : F k := .imp f .bot
def both (f g : F k) : F k := neg (.imp f (neg g))
def letter : F k := .atom 0

def chi : Nat → F k
  | 0 => .always empty letter
  | n+1 => both letter (.next grand (both (neg letter) (.next grand (chi n))))

def root (m : Nat) : F k := both (chi m) (.next grand (.always empty (neg letter)))
def mark (m : Nat) : F k := .next grand (root m)

variable (D : Arena k S A) (V : Fin 1 → S → Prop) {s : S}

theorem splitBoth {f g : F k} (h : D.models V (both f g) s) :
    D.models V f s ∧ D.models V g s :=
  ⟨Classical.byContradiction fun n => h (fun u => (n u).elim),
   Classical.byContradiction fun n => h (fun _ => n)⟩

theorem step {f : F k} (h : D.models V (.next grand f) s) :
    ∃ j, D.models V f (D.δ s j) :=
  (D.game.cpre_all_iff _ _).mp ((D.next_iff grand _ _).mp h)

theorem persist {f : F k} (h : D.models V (.always empty f) s) :
    D.models V f s ∧ ∀ j, D.models V (.always empty f) (D.δ s j) := by
  have a (t : S) : D.models V (.always empty f) t ↔ D.game.safe empty (D.models V f) t :=
    D.strategies empty t (fun π => ∀ n, D.models V f (π n))
  have b := D.game.safe_postfixed ((a s).mp h)
  exact ⟨b.1,fun j => (a _).mpr ((D.game.cpre_empty_iff ..).mp b.2 j)⟩

theorem positive (m : Nat) (h : D.models V (chi m) s) : V 0 s := by
  cases m with
  | zero => exact (persist D V (f:=letter) h).1
  | succ n => exact (splitBoth D V (f:=letter)
      (g:=.next grand (both (neg letter) (.next grand (chi n)))) h).1

theorem obstruction (m : Nat) (f : F k) (forces : ∀ t, D.models V f t → D.models V (mark m) t) :
    ¬ D.models V (.always empty f) s := by
  intro h
  obtain ⟨a,b⟩ := persist D V h
  obtain ⟨j,r⟩ := step D V (f:=root m) (forces s a)
  obtain ⟨_,exit⟩ := splitBoth D V (f:=chi m) (g:=.next grand (.always empty (neg letter))) r
  obtain ⟨l,u⟩ := step D V exit
  have e := (persist D V ((persist D V (b j)).2 l)).1
  obtain ⟨v,q⟩ := step D V (f:=root m) (forces _ e)
  have no := (persist D V ((persist D V u).2 v)).1
  exact no (positive D V m (splitBoth D V (f:=chi m)
    (g:=.next grand (.always empty (neg letter))) q).1)

theorem impossible (pos : 0 < k) (m : Nat) : ¬ Satisfiable pos (.always empty (mark m)) := by
  rintro ⟨_,_,G,W,_,h⟩
  exact obstruction G W m (mark m) (fun _ u => u) h

theorem guarded (pos : 0 < k) (m : Nat) (f : F k) :
    ¬ Satisfiable pos (.always empty (both (mark m) f)) := by
  rintro ⟨_,_,G,W,_,h⟩
  exact obstruction G W m _ (fun _ u => (splitBoth G W u).1) h

def top : F k := .imp .bot .bot

theorem unguarded (pos : 0 < k) : Satisfiable pos (.always empty top) := by
  let G : Arena k Unit Unit :=
    { act := fun _ _ _ => True
      live := fun _ _ => ⟨(),trivial⟩
      δ := fun _ _ => () }
  exact ⟨Unit,Unit,G,fun _ _ => False,(),fun _ h => h.elim,fun _ _ _ u => u⟩

/-- This particular classical ATL guard fails even on a tautology.
It is not the fixed-length block translation. -/
theorem contrast (pos : 0 < k) (m : Nat) :
    Satisfiable pos (.always empty top) ∧
    ¬ Satisfiable pos (.always empty (both (mark m) top)) :=
  ⟨unguarded pos,guarded pos m _⟩

end ATL.SingleArena.Guard
