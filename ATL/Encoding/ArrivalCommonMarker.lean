import ATL.Encoding.ArrivalCommonRoundTrip

/-! A one-bit delay lets the controller test for end of input before
moving past the last destination. Leave cell one blank during the
outward sweep. Its bit stays in the control until the return to cell one,
when the head writes it and steps left into the halting state. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
open Physical Complexity

inductive PC where
  | start
  | first (a : Bool)
  | second (b : Bool)
  | write (marker pending : Bool)
  | back (marker : Bool)
  | done
  deriving DecidableEq, Repr

structure Pair where
  pc : PC
  source : Physical.Tape
  dest : Physical.Tape

def rule (q : PC) (s d : Cell) : PC × Command × Command :=
  match q,s with
  | .start,none => (.done,⟨none,.stay⟩,⟨d,.stay⟩)
  | .start,some a => (.first a,⟨none,.left⟩,⟨d,.stay⟩)
  | .first a,none => (.done,⟨none,.stay⟩,⟨some a,.stay⟩)
  | .first a,some b => (.second b,⟨none,.left⟩,⟨some a,.right⟩)
  | .second b,none => (.done,⟨none,.stay⟩,⟨some b,.left⟩)
  | .second b,some c => (.write b c,⟨none,.left⟩,⟨none,.right⟩)
  | .write b c,none => (.back b,⟨none,.stay⟩,⟨some c,.left⟩)
  | .write b c,some e => (.write b e,⟨none,.left⟩,⟨some c,.right⟩)
  | .back b,_ => if d.isSome then (.back b,⟨s,.stay⟩,⟨d,.left⟩)
                 else (.done,⟨s,.stay⟩,⟨some b,.left⟩)
  | .done,_ => (.done,⟨s,.stay⟩,⟨d,.stay⟩)

def step (x : Pair) : Pair :=
  let z := rule x.pc (Physical.scan x.source) (Physical.scan x.dest)
  ⟨z.1,move x.source z.2.1,move x.dest z.2.2⟩

def run : Nat → Pair → Pair
  | 0,x => x
  | n+1,x => run n (step x)

def boot (w : Word) : Pair := ⟨.start,place w,place []⟩
def final (w : Word) : Pair := ⟨.done,place [],located w 0⟩

theorem add (m n : Nat) (x : Pair) : run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,ih]; rfl

def mask (t : Physical.Tape) : Physical.Tape :=
  ⟨t.head,fun j => if j = 1 then none else t.cells j⟩

theorem commute (t : Physical.Tape) (c : Command) (h : t.head ≠ 1) :
    move (mask t) c = mask (move t c) := by
  simp only [move,mask]
  congr 1
  funext j
  by_cases e : j = 1
  · subst j; simp [Ne.symm h]
  · simp [e]

theorem blank : next [] = place [] := by
  simp [next,located,place]
  funext j; simp [content,cells]

theorem skip (a b : Bool) :
    move (next [a]) ⟨none,.right⟩ = mask (next [a,b]) := by
  erw [← append [a] b]
  simp only [mask,move,next,located,List.length_singleton]
  congr 1
  funext j
  by_cases h : j = 1 <;> simp [h]

theorem fill (a b : Bool) (x : Word) :
    move (mask (located (a::b::x) 1)) ⟨some b,.left⟩ = located (a::b::x) 0 := by
  simp only [mask,move,located,Motion.offset]
  congr 1
  funext j
  by_cases h : j = 1
  · subst j; rfl
  · simp [h]

theorem enter (a b : Bool) (x : Word) :
    run 2 (boot (a::b::x)) = ⟨.second b,place x,next [a]⟩ := by
  have keep : move (place []) ⟨none,.stay⟩ = place [] := stay _
  have put : move (place []) ⟨some a,.right⟩ = next [a] := by
    rw [← blank]; exact append [] a
  simp only [run,boot,step,top,List.head?_cons,List.head?_nil,rule,pop,keep,put]

theorem third (a b c : Bool) (x : Word) :
    run 3 (boot (a::b::c::x)) = ⟨.write b c,place x,mask (next [a,b])⟩ := by
  rw [show 3 = 2+1 by rfl,add,enter,run,run,step,top,List.head?_cons,rule]
  simp only [pop]
  exact congrArg (Pair.mk _ _) (skip a b)

end ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
