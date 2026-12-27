import ATL.Complexity.ImplicitCellMembership
import ATL.Complexity.ATSWideMeaning

/-! The alternative reading changes only the marked binary strategic node. -/
namespace ATL.Complexity.Implicit.Cells.Wide
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
open ATSPromise.Syntax (tagAt sibling siblingEmit)
open ATSWide (marked)
def trigger (s : Source) (w : Word) :=
  tagAt true false true w ∧ tagAt false true false ((w.drop 3).drop s.players.val)

def gate (s : Source) (h w z y : Word) (i : Fin s.states.val) (j : Nat) :=
  let u := w.drop 3
  let v := u.drop s.players.val
  (¬trigger s w ∧ gateAt s h w z y i j) ∨
    (trigger s w ∧ child s h (sibling s.players.val s.atoms.val v) i ∧
      (j = 0 ∨ child s h v i ∨ query s h u z y i w.length (j-1)))

theorem physical {X : Type} {C : Context X} {s : X → Source} {w h z y : X → Word}
    {j : X → Nat} {i : (x : X) → Fin (s x).states.val}
    (v : View C s) (r : Num C (fun x => rad (s x)))
    (d : Emit C h) (e : Emit C w) (a : Emit C z) (o : Emit C y)
    (l : Num C (fun x => (i x).val)) (n : Num C j) :
    Test C (fun x => gate (s x) (h x) (w x) (z x) (y x) (i x) (j x)) := by
  have u := cut (constant C 3) e
  have c := cut v.players u
  have hp := fun x => (s x).atoms.property
  have t : Test C (fun x => trigger (s x) (w x)) :=
    (Guess.eqTest e (append (ATSRetained.Family.fixed C [true,false,true]) u)).both
      (Guess.eqTest c (append (ATSRetained.Family.fixed C [false,true,false]) (cut (constant C 3) c)))
  have get {f : X → Word} (g : Emit C f) :
      Test C (fun x => child (s x) (h x) (f x) (i x)) :=
    Test.bit (bitRead d (code r (ATSRetained.Family.size g) v.states l))
  have b := get (siblingEmit v.players v.atoms hp c)
  have g := localTest (i:=i) v u a o d r (ATSRetained.Family.size e) (sub n (constant C 1)) l
  have zero : Test C (fun x => j x = 0) :=
    (Test.bit (equal n (constant C 0))).iff (by intro x; simp)
  exact (t.neg.both (gateTest (i:=i) v r d e a o l n)).either
    (t.both (b.both (zero.either ((get c).either g))))

def rule : Rule := ⟨gate,@physical⟩

theorem standardGate {s : Source} {w : Word} (t : ¬trigger s w)
    (h z y : Word) (i : Fin s.states.val) (j : Nat) :
    rule.run s h w z y i j ↔ gateAt s h w z y i j := by
  simp [rule,gate,t]

theorem tag {k p : Nat} (f : InputFormula k p) (r : Word) :
    tagAt false true false (putTree f r) ↔ marked f = true := by
  cases f <;> simp [marked,putTree,tagAt]

theorem trigger_iff {s : Source} (c : Mask s) (f g : Tree s) (r : Word) :
    trigger s (putTree (.until c f g) r) ↔ marked f = true := by
  simp only [trigger,putTree,List.drop_succ_cons,List.drop_zero]
  have e : (c.toList ++ putTree f (putTree g r)).drop s.players.val =
      putTree f (putTree g r) := by simp
  rw [e,tag]
  simp [tagAt]

end ATL.Complexity.Implicit.Cells.Wide
