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

/-- Store the vector itself. A function returning a bit can rebuild the
entire preceding round at each lookup after compiler eta expansion. -/
private abbrev Region (q : Nat) := Vector Bool q

private def atState (v : Region q) (s : Fin q) := v[s.val]

@[simp] private theorem tabulate_apply (f : Fin q → Bool) (s : Fin q) :
    atState (Vector.ofFn f) s = f s := by simp [atState]

private def pre (C : Fin k → Prop) (d : DecidablePred C) (r : Region q) :=
  S.cpreBool (fun a => @decide (C a) (d a)) (atState r)

private def safety (C : Fin k → Prop) (d : DecidablePred C) (r : Region q) : Nat → Region q
  | 0 => Vector.ofFn fun _ => true
  | n+1 =>
    let prev := safety C d r n
    Vector.ofFn fun s => atState r s && S.pre C d prev s

private def reach (C : Fin k → Prop) (d : DecidablePred C) (r t : Region q) : Nat → Region q
  | 0 => t
  | n+1 =>
    let prev := reach C d r t n
    Vector.ofFn fun s => atState t s || (atState r s && S.pre C d prev s)

/-- Boolean model checking for the original ATL syntax over a finite table. -/
private def checkRegion (labels : ∀ s, DecidablePred (S.label s)) :
    (f : Formula (Fin k) (Fin p)) → f.CoalitionDecisions → Region q
  | .atom a, _ => Vector.ofFn fun s => @decide (S.label s a) (labels s a)
  | .neg f, d =>
    let child := checkRegion labels f d
    Vector.ofFn fun s => !(atState child s)
  | .disj f g, d =>
    let left := checkRegion labels f d.1
    let right := checkRegion labels g d.2
    Vector.ofFn fun s => atState left s || atState right s
  | .next C f, d => Vector.ofFn (S.pre C d.1 (checkRegion labels f d.2))
  | .always C f, d => S.safety C d.1 (checkRegion labels f d.2) q
  | .until C f g, d => S.reach C d.1 (checkRegion labels f d.2.1) (checkRegion labels g d.2.2) q

/-- Evaluate at the designated state using the stored truth region. -/
def check (labels : ∀ s, DecidablePred (S.label s))
    (f : Formula (Fin k) (Fin p)) (d : f.CoalitionDecisions) (s : Fin q) : Bool :=
  atState (S.checkRegion labels f d) s

private def Represents (r : Region q) (P : Fin q → Prop) := ∀ s, atState r s = true ↔ P s

private theorem pre_correct (C : Fin k → Prop) (d : DecidablePred C)
    {r : Region q} {P : Fin q → Prop} (h : Represents r P) :
    ∀ s, S.pre C d r s = true ↔ S.toModel.cpre C P s := by
  letI : DecidablePred C := d
  intro s
  have eq : (fun t => atState r t = true) = P := funext fun t => propext (h t)
  simpa only [pre, decide_eq_true_eq, eq] using
    S.cpreBool_correct (fun a => decide (C a)) (atState r) s

private theorem safety_correct (C : Fin k → Prop) (d : DecidablePred C)
    {r : Region q} {P : Fin q → Prop} (h : Represents r P) (n : Nat) :
    Represents (S.safety C d r n) (S.toModel.safeLayer C P n) := by
  induction n with
  | zero => intro s; simp [safety, Game.safeLayer]
  | succ n ih =>
    intro s
    simp only [safety, tabulate_apply, Bool.and_eq_true, h s, S.pre_correct C d ih s, Game.safeLayer]

private theorem reach_correct (C : Fin k → Prop) (d : DecidablePred C)
    {r t : Region q} {P T : Fin q → Prop} (h : Represents r P) (ht : Represents t T) (n : Nat) :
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
  suffices all : ∀ (e : f.CoalitionDecisions), Represents (S.checkRegion labels f e) (S.toModel.region f) from all d s
  clear d s
  induction f with
  | atom a => intro e v; simp [checkRegion, Model.region, toModel]
  | neg f ih =>
    intro e v
    simpa [checkRegion, Model.region] using not_congr (ih e v)
  | disj f g ih jh =>
    intro e v
    simp [checkRegion, tabulate_apply, Model.region, ih e.1 v, jh e.2 v]
  | next C f ih =>
    intro e v
    simpa only [checkRegion, tabulate_apply, Model.region] using S.pre_correct C e.1 (ih e.2) v
  | always C f ih => exact fun e => S.safety_correct C e.1 (ih e.2) q
  | «until» C f g ih jh => exact fun e => S.reach_correct C e.1 (ih e.2.1) (jh e.2.2) q

end ATL.FiniteCGS
