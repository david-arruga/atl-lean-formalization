import ATL.Model.FiniteRegions
import ATL.Model.FinitePredecessor

namespace ATL.Formula

/-- Only coalitions occurring in the input formula need membership decisions. -/
def CoalitionDecisions {Agent Atom : Type} : Formula Agent Atom → Type
  | .atom _ => Unit
  | .neg f => CoalitionDecisions f
  | .disj f g => CoalitionDecisions f × CoalitionDecisions g
  | .next C f | .always C f => DecidablePred C × CoalitionDecisions f
  | .until C f g => DecidablePred C × CoalitionDecisions f × CoalitionDecisions g

end ATL.Formula

namespace ATL.FiniteCGS
variable {k q p : Nat} (S : FiniteCGS k q p)

/-- Materialize a round before using it as a successor lookup. -/
private def tabulate (f : Fin q → Bool) : Fin q → Bool :=
  let v := Vector.ofFn f
  fun s => v[s.val]

@[simp] private theorem tabulate_apply (f : Fin q → Bool) (s : Fin q) : tabulate f s = f s := by
  simp [tabulate]

private def pre (C : Fin k → Prop) (d : DecidablePred C) (r : Fin q → Bool) :=
  S.cpreBool (fun a => @decide (C a) (d a)) r

private def safety (C : Fin k → Prop) (d : DecidablePred C) (r : Fin q → Bool) : Nat → Fin q → Bool
  | 0 => fun _ => true
  | n+1 =>
    let prev := safety C d r n
    tabulate fun s => r s && S.pre C d prev s

private def reach (C : Fin k → Prop) (d : DecidablePred C) (r t : Fin q → Bool) : Nat → Fin q → Bool
  | 0 => t
  | n+1 =>
    let prev := reach C d r t n
    tabulate fun s => t s || (r s && S.pre C d prev s)

/-- Boolean model checking for the original ATL syntax over a finite table. -/
def check (labels : ∀ s, DecidablePred (S.label s)) :
    (f : Formula (Fin k) (Fin p)) → f.CoalitionDecisions → Fin q → Bool
  | .atom a, _ => fun s => @decide (S.label s a) (labels s a)
  | .neg f, d =>
    let child := check labels f d
    tabulate fun s => !(child s)
  | .disj f g, d =>
    let left := check labels f d.1
    let right := check labels g d.2
    tabulate fun s => left s || right s
  | .next C f, d => tabulate (S.pre C d.1 (check labels f d.2))
  | .always C f, d => S.safety C d.1 (check labels f d.2) q
  | .until C f g, d => S.reach C d.1 (check labels f d.2.1) (check labels g d.2.2) q

private def Represents (r : Fin q → Bool) (P : Fin q → Prop) := ∀ s, r s = true ↔ P s

private theorem pre_correct (C : Fin k → Prop) (d : DecidablePred C)
    {r : Fin q → Bool} {P : Fin q → Prop} (h : Represents r P) :
    Represents (S.pre C d r) (S.toModel.cpre C P) := by
  letI : DecidablePred C := d
  intro s
  have eq : (fun t => r t = true) = P := funext fun t => propext (h t)
  simpa only [pre, decide_eq_true_eq, eq] using
    S.cpreBool_correct (fun a => decide (C a)) r s

private theorem safety_correct (C : Fin k → Prop) (d : DecidablePred C)
    {r : Fin q → Bool} {P : Fin q → Prop} (h : Represents r P) (n : Nat) :
    Represents (S.safety C d r n) (S.toModel.safeLayer C P n) := by
  induction n with
  | zero => intro s; simp [safety, Game.safeLayer]
  | succ n ih =>
    intro s
    simp only [safety, tabulate_apply, Bool.and_eq_true, h s, S.pre_correct C d ih s, Game.safeLayer]

private theorem reach_correct (C : Fin k → Prop) (d : DecidablePred C)
    {r t : Fin q → Bool} {P T : Fin q → Prop} (h : Represents r P) (ht : Represents t T) (n : Nat) :
    Represents (S.reach C d r t n) (S.toModel.untilLayer C P T n) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    intro s
    simp only [reach, tabulate_apply, Bool.or_eq_true, Bool.and_eq_true, h s, ht s,
      S.pre_correct C d ih s, Game.untilLayer, Game.untilStep]

/-- Every computed answer agrees with pure, perfect-recall strategy semantics. -/
theorem check_correct (labels : ∀ s, DecidablePred (S.label s))
    (f : Formula (Fin k) (Fin p)) (d : f.CoalitionDecisions) (s : Fin q) :
    S.check labels f d s = true ↔ S.toModel.Satisfies f s := by
  rw [← S.toModel.region_eq_satisfies f]
  suffices all : ∀ (e : f.CoalitionDecisions), Represents (S.check labels f e) (S.toModel.region f) from all d s
  clear d s
  induction f with
  | atom a => intro e v; simp [check, Model.region, toModel]
  | neg f ih =>
    intro e v
    simpa [check, Model.region] using not_congr (ih e v)
  | disj f g ih jh =>
    intro e v
    simp [check, Model.region, ih e.1 v, jh e.2 v]
  | next C f ih =>
    intro e v
    simpa only [check, tabulate_apply, Model.region] using S.pre_correct C e.1 (ih e.2) v
  | always C f ih => exact fun e => S.safety_correct C e.1 (ih e.2) q
  | «until» C f g ih jh => exact fun e => S.reach_correct C e.1 (ih e.2.1) (jh e.2.2) q

end ATL.FiniteCGS
