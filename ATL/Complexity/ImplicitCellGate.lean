import ATL.Complexity.ImplicitCellLocal

/-! Original six-tag gate with two independent profile blocks at each strategic step. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
open ATSPromise.Syntax (tagAt sibling siblingEmit)
def child (s : Source) (h w : Word) (i : Fin s.states.val) :=
  bit h (slot (rad s) w.length (width s) i.val) = true

def gateAt (s : Source) (h w z y : Word) (i : Fin s.states.val) (j : Nat) : Prop :=
  let u := w.drop 3
  let v := u.drop s.players.val
  let right := sibling s.players.val s.atoms.val
  let read := child s h
  let step := query s h u z y i
  (tagAt false false false w ∧ bit (s.rows i).labels.toList
    (Destination.decodedValue s.atoms.val u) = true) ∨
  (tagAt false false true w ∧ ¬read u i) ∨
  (tagAt false true false w ∧ (read u i ∨ read (right u) i)) ∨
  (tagAt false true true w ∧ step v.length (width s)) ∨
  (tagAt true false false w ∧
    (j = 0 ∨ (read v i ∧ step w.length (j-1)))) ∨
  (tagAt true false true w ∧
    (read (right v) i ∨ (¬ j = 0 ∧ read v i ∧ step w.length (j-1))))

variable {X : Type} {C : Context X} {s : X → Source} {w h z y : X → Word}
  {j : X → Nat} {i : (x : X) → Fin (s x).states.val}

theorem radix (a : Emit C (fun x => wire (s x))) :
    Num C (fun x => rad (s x)) :=
  plus (ATSRetained.Family.size a) (constant C 2)

theorem labelRead (v : View C s) (l : Num C (fun x => (i x).val)) :
    Emit C (fun x => ((s x).rows (i x)).labels.toList) := by
  exact (Access.columns (r:=fun x => (s x).rows (i x)) v.atoms (v.atRow (i:=i) l)).1

theorem gateTest (v : View C s) (r : Num C (fun x => rad (s x)))
    (d : Emit C h) (e : Emit C w) (a : Emit C z) (o : Emit C y)
    (l : Num C (fun x => (i x).val)) (n : Num C j) :
    Test C (fun x => gateAt (s x) (h x) (w x) (z x) (y x) (i x) (j x)) := by
  have u := cut (constant C 3) e
  have c := cut v.players u
  have hp := fun x => (s x).atoms.property
  have tag (x y b : Bool) : Test C (fun t => tagAt x y b (w t)) :=
    Guess.eqTest e (append (ATSRetained.Family.fixed C [x,y,b]) u)
  have read {f : X → Word} (g : Emit C f) :
      Test C (fun x => child (s x) (h x) (f x) (i x)) :=
    Test.bit (bitRead d (code r (ATSRetained.Family.size g) v.states l))
  have b := Test.bit (bitRead (labelRead (i:=i) v l) (Destination.read v.atoms hp u).2.1)
  have y := read (siblingEmit v.players v.atoms hp u)
  have t := read (siblingEmit v.players v.atoms hp c)
  have f := localTest (i:=i) v u a o d r (ATSRetained.Family.size c) v.states l
  have g := localTest (i:=i) v u a o d r (ATSRetained.Family.size e) (sub n (constant C 1)) l
  have zero : Test C (fun x => j x = 0) :=
    (Test.bit (equal n (constant C 0))).iff (by intro x; simp)
  exact ((tag false false false).both b).either
    (((tag false false true).both (read u).neg).either
    (((tag false true false).both ((read u).either y)).either
    (((tag false true true).both f).either
    (((tag true false false).both (zero.either ((read c).both g))).either
     ((tag true false true).both (t.either (zero.neg.both ((read c).both g))))))))

end ATL.Complexity.Implicit.Cells
