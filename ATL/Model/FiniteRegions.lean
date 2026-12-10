import ATL.Model.FiniteUntil
import ATL.Game.Always

/-! Bounded region iteration for classical ATL (AHK §4.1, Figure 3).
Regions are predicates. The predecessor quantifies over legal actions. -/
namespace ATL.Game

variable {Agent : Type} {q : Nat} (G : Game Agent (Fin q))

/-- Start at the full state space and remove states unable to preserve safety. -/
def safeLayer (C : Agent → Prop) (P : Fin q → Prop) : Nat → Fin q → Prop
  | 0 => fun _ => True
  | n+1 => fun s => P s ∧ G.cpre C (G.safeLayer C P n) s

theorem safeLayer_stable (C : Agent → Prop) (P : Fin q → Prop) :
    G.safeLayer C P q = G.safeLayer C P (q+1) := by
  let L := G.safeLayer C P
  have descending (n : Nat) (s : Fin q) : L (n+1) s → L n s := by
    induction n generalizing s with
    | zero => exact fun _ => trivial
    | succ n ih => exact fun h => ⟨h.1, G.cpre_mono C ih h.2⟩
  let outside (n : Nat) (s : Fin q) := ¬ L n s
  have recover (n : Nat) (h : outside n = outside (n+1)) : L n = L (n+1) := by
    funext s
    apply propext
    refine ⟨fun hs => Classical.byContradiction (fun hn => ?_), descending n s⟩
    exact ((Iff.of_eq (congrFun h s)).mpr hn) hs
  apply recover
  apply finiteLayer_stable outside (fun n s hn hs => hn (descending n s hs))
  intro n h
  have eq := recover n h
  exact congrArg (fun (Y : Fin q → Prop) s => ¬ (P s ∧ G.cpre C Y s)) eq

/-- The qth approximation equals the infinite-path safety region. -/
theorem safe_iff_layer (C : Agent → Prop) (P : Fin q → Prop) (s : Fin q) :
    G.safe C P s ↔ G.safeLayer C P q s := by
  constructor
  · have include (n : Nat) (v : Fin q) (h : G.safe C P v) : G.safeLayer C P n v := by
      induction n generalizing v with
      | zero => trivial
      | succ n ih =>
        have step := G.safe_postfixed h
        exact ⟨step.1, G.cpre_mono C ih step.2⟩
    exact include q s
  · apply G.safe_of_invariant C P (G.safeLayer C P q)
    intro v hv
    exact (congrFun (G.safeLayer_stable C P) v) ▸ hv

end ATL.Game

namespace ATL.Model
variable {Agent Atom : Type} {q : Nat} (M : Model Agent (Fin q) Atom)

/-- Interpret all six constructors using state regions and bounded iterations. -/
def region : Formula Agent Atom → Fin q → Prop
  | .atom p => fun s => M.label s p
  | .neg f => fun s => ¬ M.region f s
  | .disj f g => fun s => M.region f s ∨ M.region g s
  | .next C f => M.cpre C (M.region f)
  | .always C f => M.safeLayer C (M.region f) q
  | .until C f g => M.untilLayer C (M.region f) (M.region g) q

/-- Region evaluation agrees with the strategy-and-path semantics, including nesting. -/
theorem region_eq_satisfies (f : Formula Agent Atom) : M.region f = M.Satisfies f := by
  induction f with
  | atom => rfl
  | neg f ih => simp only [region, Satisfies, ih]
  | disj f g ih jh => simp only [region, Satisfies, ih, jh]
  | next C f ih =>
    simp only [region, ih]
    exact funext fun s => propext (M.satisfies_next_iff_cpre C f s).symm
  | always C f ih =>
    simp only [region, ih]
    exact funext fun s => propext (M.safe_iff_layer C (M.Satisfies f) s).symm
  | «until» C f g ih jh =>
    simp only [region, ih, jh]
    exact funext fun s => propext (M.reachUntil_iff_layer C (M.Satisfies f) (M.Satisfies g) s).symm

end ATL.Model
