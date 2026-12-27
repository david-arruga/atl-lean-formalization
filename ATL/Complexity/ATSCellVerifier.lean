import ATL.Complexity.ATSCellDispatch

/-! A single ordinary verifier for all rounds and hypothetical
prefixes. The initial result records illegal input, so it blocks
every later round on an actual illegal computation. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed ATSPromise ATSRetained.Family

namespace Rule
variable (R : Rule)

def task (w h z : Word) (r : Nat) :=
  (r = 0 ∧ (¬ Parsed w ∨ fails w z)) ∨
    (¬r = 0 ∧ ¬bit h 0 = true ∧ ∃ s, Wire.decode w = some s ∧ body R s h z r)

theorem taskTest {X : Type} {C : Context X} {w h z : X → Word} {r : X → Nat}
    (clock : Num C C.size) (u : Emit C w) (d : Emit C h) (a : Emit C z) (n : Num C r) :
    Test C (fun x => task R (w x) (h x) (z x) (r x)) := by
  have b : Test C (fun x => Parsed (w x)) := Test.bit (Checked.parsedBit u)
  have zero : Test C (fun x => r x = 0) :=
    (Test.bit (equal n (constant C 0))).iff (by intro x; simp)
  have e := (Test.bit (bitRead d (constant C 0))).neg
  apply (zero.both (b.neg.either (failureTest clock u a))).either
  apply zero.neg.both
  apply e.both
  let f := Subtype.val (p:=fun x => Parsed (w x))
  let s := fun y => sourceOf (w (f y)) y.property
  have v : View (restrict C (fun x => Parsed (w x))) s :=
    sourceView (reindex f u) (fun y => y.property)
  have q (y) : wire (s y) = w (f y) := ((Wire.decode_iff ..).mp (decodedAt _ y.property)).symm
  have g : Emit (restrict C (fun x => Parsed (w x))) (fun y => wire (s y)) := by
    simpa only [q] using reindex f u
  have t := bodyTest R v g (reindex f d) (reindex f a) (reindex f n)
  have l := guarded clock b (q:=fun x => ∃ j, Wire.decode (w x) = some j ∧
      body R j (h x) (z x) (r x)) (t.iff (by
        intro y
        rw [decodedAt _ y.property]
        exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨j,e,h⟩; cases e; exact h⟩))
  exact l.iff (by
    intro x
    exact ⟨And.right,fun t => ⟨by obtain ⟨s,e,_⟩ := t; exact Option.isSome_iff_exists.mpr ⟨s,e⟩,t⟩⟩)

def Implements (V : Language) :=
  ∀ (w : Word) (a : Fin (span w) → Bool) (r : Fin (span w)) (z : Word),
    V (ATSSequential.input w a r z) ↔ task R w (List.ofFn (ATSSequential.earlier a r)) z r.val

theorem verifier : ∃ V : Language, InP V ∧ Implements R V := by
  obtain ⟨u,n,d,a⟩ := ports
  obtain ⟨V,p,t⟩ := onWords packet (taskTest R timer u d a n)
  exact ⟨V,p,fun w b r z => t ⟨w,b,r,z⟩⟩

end Rule

def task := Rule.task standard

def Implements := Rule.Implements standard

theorem taskTest {X : Type} {C : Context X} {w h z : X → Word} {r : X → Nat}
    (clock : Num C C.size) (u : Emit C w) (d : Emit C h) (a : Emit C z) (n : Num C r) :
    Test C (fun x => task (w x) (h x) (z x) (r x)) :=
  Rule.taskTest standard clock u d a n

theorem verifier : ∃ V : Language, InP V ∧ Implements V :=
  Rule.verifier standard

end ATL.Complexity.ATSCell
