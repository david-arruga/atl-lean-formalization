import ATL.Complexity.SerialToken

/-! Reject incomplete trees, surplus fields and off-fragment encodings
before any output. The low track only grows at a binary disjunction. -/
namespace ATL.Complexity.Serial
open Encoding BinaryCounter

def eof := Prog.atom fun i c => {write := c,flag := i.isNone}
def scan := seq (.loop body) (.branch (check Ink.home) stop (seq left eof))

variable {w r x y : Word} {B p : Nat}

theorem rejected (g : Run w B body (base r x y) (base t x y) false []) :
    Run w B scan (base r x y) (base t x y) false [] :=
  thenRun (.done g) (yes (plain (Nat.zero_le _) rfl) (skip (Nat.zero_le _) false))

theorem complete {t z : Word} (g : Run w B body (base r x y) (point t x z 1) false []) :
    Run w B scan (base r x y) (base t x z) t.isEmpty [] := by
  have e : Run w B eof (base t x z) (base t x z) t.isEmpty [] := by
    apply plain (Nat.zero_le _)
    cases t <;> rfl
  have m : Run w B (check Ink.home) (point t x z 1) (point t x z 1) false [] :=
    plain (g.room (Nat.zero_le _)) rfl
  exact thenRun (.done g) (no m (thenRun (left_run 0 (Nat.zero_le _)) e))

def Scanned (w : Word) (B p : Nat) (r x y : Word) : Prop :=
  ∃ t z b, Run w B scan (base r x y) (base t x z) b [] ∧
    (b = true ↔ Forest p (value y + 1) r)

theorem continue_scan {t z : Word} {d : Nat} (q : token p r = some (d,t))
    (eq : value z + 1 = value y + d)
    (g : Run w B body (base r x y) (base t x z) true [])
    (h : Scanned w B p t x z) : Scanned w B p r x y := by
  obtain ⟨a,c,b,u,e⟩ := h
  rw [eq] at e
  exact ⟨a,c,b,prepend g u,e.trans (forest_iff q).symm⟩

theorem validate (sz : x.length = indexWidth p) (e : value x + 1 = p)
    (rx : x.length ≤ B) (ry : y.length ≤ B) (bound : value y + r.length < 2^B) :
    Scanned w B p r x y := by
  induction n : r.length using Nat.strongRecOn generalizing r y with
  | ind n ih =>
    have g := body_run (w := w) (r := r) sz e rx ry
    cases q : token p r with
    | none =>
      rw [q] at g
      obtain ⟨t,a⟩ := g
      refine ⟨_,_,_,rejected a,iff_of_false (by decide) ?_⟩
      intro f
      obtain ⟨_,_,h,_⟩ := peel f
      rw [q] at h
      contradiction
    | some pair =>
      obtain ⟨d,t⟩ := pair
      have ⟨short,ar⟩ := smaller q
      rw [q] at g
      have step (z : Word) (room : z.length ≤ B) (eq : value z + 1 = value y + d)
          (a : Run w B body (base r x y) (base t x z) true []) : Scanned w B p r x y :=
        continue_scan q eq a (ih t.length (by omega) room (by omega) rfl)
      cases d with
      | zero =>
        simp only [Result] at g
        by_cases zero : value y = 0
        · simp only [zero,↓reduceIte,ne_eq,not_true_eq_false,decide_false] at g
          refine ⟨_,_,_,complete g,?_⟩
          rw [forest_iff q,zero,List.isEmpty_iff]
          constructor
          · rintro rfl; exact .nil
          · intro f; cases f; rfl
        · rw [decide_eq_true zero,if_neg zero] at g
          exact step (shrink y) (by rwa [shrink_length]) (shrink_value y zero) g
      | succ d =>
        cases d with
        | zero => exact step y ry rfl g
        | succ d =>
          have : d = 0 := by omega
          subst d
          exact step (bump y) (bump_width y ry (by omega)) (by rw [bump_value]) g

end ATL.Complexity.Serial
