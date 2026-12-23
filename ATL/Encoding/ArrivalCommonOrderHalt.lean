import ATL.Encoding.ArrivalCommonOrderTime

/-! Compare prepared physical runs in their own wire orders. Both
finish at the caller's suffix and agree with the abstract row pass.
Only the prefix before the first singleton affects the time difference. -/
namespace ATL.Encoding.Listed.Forward.Common.Order
open Scanner

def duration {k p u : Nat} (r : Row k p u) := 2*(rowTime r+1)

def Contract {k p u : Nat} (r : Row k p u) (hp : 0 < p) (t : Nat) : Prop :=
  ∀ s o : Word,
    let i := (RowPass.inputField k p u hp).bits r ++ s
    let y := (RowPass.outputField k p u hp).bits (pack r) ++ o
    First (boot k p u 1 i o) t (result k p u s y) ∧
      RowPass.run k p u hp i o = some (s,y)

theorem exact_halt {k p u : Nat} (r : Row k p u) (hp : 0 < p) (t : Nat) :
    Contract r hp t ↔ t = duration r := by
  constructor
  · intro h
    have e := (h [] []).1.2
    have a := (one r hp [] []).1.2
    exact Nat.le_antisymm ((e _).mp ((a _).mpr (Nat.le_refl _)))
      ((a _).mp ((e _).mpr (Nat.le_refl _)))
  · rintro rfl s o
    exact one r hp s o

theorem difference (x : GameInput) (s : Forward.State x)
    (f g : Player x → Player x) (hf : Reorders f) (hg : Reorders g)
    (as bs cs : List (Player x)) (a b : Player x)
    (late : sequenceOf f = as ++ a::bs) (early : sequenceOf g = b::cs)
    (h : ∀ i ∈ as, x.game.moveCount s i ≠ 1)
    (one : x.game.moveCount s a = 1) (other : x.game.moveCount s b = 1) :
    let l := permute (Forward.row x s) f
    let e := permute (Forward.row x s) g
    let hp := x.atoms.property
    (ordinary l).length = (ordinary e).length ∧
    (Scanner.compact l).length = (Scanner.compact e).length ∧
    Contract e hp (duration e) ∧
    Contract l hp (duration e + 2*(as.map (visitCharge x s)).sum) := by
  intro l e hp
  obtain ⟨i,o,c⟩ := delayed x s f g hf hg as bs cs a b late early h one other
  refine ⟨i,o,(exact_halt ..).mpr rfl,(exact_halt ..).mpr ?_⟩
  change rowTime l = rowTime e + _ at c
  unfold duration
  omega

end ATL.Encoding.Listed.Forward.Common.Order
