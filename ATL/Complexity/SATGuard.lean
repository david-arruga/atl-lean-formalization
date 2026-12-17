import ATL.Complexity.SATMask

/-! Conditional execution for comparisons with explicit negation and X. -/
namespace ATL.Complexity.SATGuard
open Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual SATWindow SATIntervals SATLiteral

variable {x : FormulaInput} {p : Pins} {A D : Program} {i j c d : Nat}
local notation "B" => List.length (encodeFormula x)
local notation "F" => InputFormula x.players x.atoms

theorem raise {b : Bool} (h : Tests x p A b c) (le : c ≤ d) : Tests x p A b d := by
  intro u hu
  obtain ⟨t,l,v⟩ := h u hu
  exact ⟨t,Nat.le_trans l le,v⟩

theorem both {b e : Bool} (h : Tests x p A b c) (g : Tests x p D e d) :
    Tests x p (seq A D) (b && e) (c+d) := by
  intro u hu
  obtain ⟨_,l,i,hi,a⟩ := h u hu
  cases b with
  | false => exact ⟨_,by omega,i,hi,fail _ a⟩
  | true =>
    obtain ⟨_,r,j,hj,v⟩ := g i hi
    exact ⟨_,Nat.add_le_add l r,j,hj,pass a v⟩

theorem reject (D : Program) (h : Tests x p A false c) :
    Tests x p (seq A D) false c := by
  intro u hu
  obtain ⟨_,l,i,hi,a⟩ := h u hu
  exact ⟨_,l,i,hi,fail _ a⟩

def guard (A : Program) (w : Word) (D : Program) := seq (seq A (literal w)) D

theorem miss {f : F} {w r : Word} (D : Program) (hi : Hits x p A i c)
    (u : At x i f) (len : w.length = 3) (bad : (payload f).take 3 ≠ w) :
    Tests x p (guard A w D) (payload f == w ++ r) c.succ.succ.succ := by
  have ne : payload f ≠ w ++ r := by
    intro e
    apply bad
    rw [e,← len,List.take_left]
  have a := tag hi u w len
  simp only [beq_eq_false_iff_ne.mpr bad] at a
  rw [beq_eq_false_iff_ne.mpr ne]
  exact reject D a

theorem neg {f : F} {r : Word} (hi : Hits x p A i c) (u : At x i f)
    (sub : ∀ g : F, Hits x p (down A) (i+3) (c+(B+1)) → At x (i+3) g →
      Tests x p D (payload g == r) d) :
    Tests x p (guard A notTag D) (payload f == notTag ++ r) (c+3+d) := by
  cases f with
  | neg g =>
    obtain ⟨a,b⟩ := negChild u
    have t : Tests x p (seq A (literal notTag)) true (c+3) := tag hi u notTag rfl
    have v := both t (sub g (hi.child a) b)
    rw [Bool.true_and] at v
    simpa [guard,notTag,payload,putTree,List.cons_beq_cons] using v
  | _ => exact raise (miss D hi u rfl (by simp [payload,putTree,notTag])) (by omega)

def step (A D : Program) := guard A nextTag
  (seq (SATMask.test A D) (body (down A) D))

def price (n c d : Nat) := c+3+(
  cost n (c+3) (d+3) (c+(n+1)) (d+(n+1)) +
  cost n (c+(n+1)) d (c+(n+1)+SATEnd.budget n) (d+SATEnd.budget n))

theorem next {f g : F} {k : Kind} (pos : 0 < x.players)
    (hi : Hits x p A i c) (hj : Hits x p D j d)
    (u : At x i f) (v : At x j g) (h : k ∈ kinds (payload g))
    (gen : k = .step ∨ k = .negStep) :
    Tests x p (step A D) (payload f == render x.players (payload g) .step) (price B c d) := by
  rw [render]
  cases f with
  | next z a =>
    have t : Tests x p (seq A (literal nextTag)) true (c+3) := tag hi u nextTag rfl
    obtain ⟨gap,w⟩ := nextChild u
    have q := both t (both (SATMask.compare hi hj u v h gen) (bodies pos (hi.child gap) hj w v))
    rw [Bool.true_and,← SATMask.split h gen z a] at q
    exact q
  | _ => exact raise (miss _ hi u rfl (by simp [payload,putTree,nextTag])) (by unfold price; omega)

end ATL.Complexity.SATGuard
