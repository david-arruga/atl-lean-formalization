import ATL.Complexity.ImplicitWideRelease

/-! A second total word language and the canonical embedding of all seven constructors. -/
namespace ATL.Complexity.Implicit.Cells.Wide
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
open ATSWide (meaning marked pack pack_sound)
variable {s : Source} {h : Word}

def Holds (w : Word) :=
  ∃ x, Wire.decode w = some x ∧ meaning x.model (ATSWide.read x.formula) x.start

theorem packed (g : Guarded.Input) (f : ATSWide.Tree g.players.val g.atoms.val)
    (a : Fin g.atoms.val) :
    Holds (Wire.encode ⟨g,pack a f⟩) ↔ meaning g.model f g.start := by
  simp only [Holds,Wire.roundTrip,Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,u⟩
    change meaning g.model (ATSWide.read (pack a f)) g.start at u
    erw [pack_sound] at u
    exact u
  · intro h
    refine ⟨_,rfl,?_⟩
    change meaning g.model (ATSWide.read (pack a f)) g.start
    erw [pack_sound]
    exact h

theorem unchanged {w : Word} (t : ¬trigger s w) : SameAt rule s w := standardGate t

theorem computed (a : rule.Stable (wire s) h)
    (f : Tree s) (r : Word) (d : Within s (putTree f r)) :
    Stored s h (putTree f r) (width s) (meaning s.model (ATSWide.read f)) := by
  induction f generalizing r with
  | atom x =>
    simp only [ATSWide.read,meaning]
    exact label a x d (unchanged (by simp [trigger,Syntax.tagAt,putTree]))
  | neg f ih =>
    simp only [ATSWide.read,meaning]
    exact complement a d (unchanged (by simp [trigger,Syntax.tagAt,putTree])) (ih _ d.cons.cons.cons)
  | disj f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := d.cons.cons.cons
    simp only [ATSWide.read,meaning]
    exact union a d (unchanged (by simp [trigger,Syntax.tagAt,putTree])) (ih _ u) (jh _ u.right)
  | next c f ih =>
    simp only [ATSWide.read,meaning]
    exact step a d (unchanged (by simp [trigger,Syntax.tagAt,putTree]))
      (ih r (Within.drop (u:=c.toList) d.cons.cons.cons))
  | always c f ih =>
    simp only [ATSWide.read,meaning]
    have t := alwaysLayers a d (unchanged (by simp [trigger,Syntax.tagAt,putTree]))
      (ih _ (Within.drop (u:=c.toList) d.cons.cons.cons)) _ (Nat.le_refl _)
    intro i
    exact (t i).trans (Game.safe_iff_layer ..).symm
  | «until» c f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := Within.drop (u:=c.toList) d.cons.cons.cons
    by_cases m : marked f = true
    · simp only [ATSWide.read]
      erw [if_pos m,meaning]
      have t := releaseLayers a m d (ih _ u) (jh _ u.right) _ (Nat.le_refl _)
      unfold width at t
      erw [ATSOracle.release_iff] at t
      exact t
    · simp only [ATSWide.read]
      erw [if_neg m,meaning]
      have t := untilLayers a d (unchanged (mt (trigger_iff ..).mp m))
        (ih _ u) (jh _ u.right) _ (Nat.le_refl _)
      intro i
      exact (t i).trans (Game.reachUntil_iff_layer ..).symm

theorem correct {w h : Word} (a : rule.Stable w h) :
    bit h (span w-1) = true ↔ Holds w := by
  cases e : Wire.decode w with
  | none => exact iff_of_false (Rule.rejected a e) (by rintro ⟨s,u,_⟩; rw [e] at u; contradiction)
  | some s =>
    have u : w = wire s := (Wire.decode_iff ..).mp e
    subst w
    rw [Rule.last a]
    simp only [Holds,e,Option.some.injEq]
    exact (computed a s.formula [] ⟨[],rfl⟩ s.start).trans
      ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩

theorem membership : InDelta3P Holds := adaptive rule correct

end ATL.Complexity.Implicit.Cells.Wide
