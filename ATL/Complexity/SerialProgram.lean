import ATL.Complexity.HardWriter

/-! A small control language for sequential scans with a binary work tape
on two tracks. The source cursor denotes the unread suffix. A reset
returns to the first bit. Each primitive emits at most one bit. -/
namespace ATL.Complexity.Serial
open Encoding

structure Ink where
  home : Bool := false
  top : Option Bool := none
  low : Option Bool := none
  deriving DecidableEq

structure State where
  rest : Word
  head : Nat
  tape : Nat → Ink

structure Action where
  write : Ink
  flag : Bool := true
  take : Bool := false
  move : Motion := .stay
  emit : Option Bool := none
  deriving DecidableEq

private def digits : List (Option Bool) := [none,some false,some true]
def alphabet : List Ink :=
  [false,true].flatMap fun b => digits.flatMap fun x => digits.map fun y => ⟨b,x,y⟩

theorem covers (c : Ink) : c ∈ alphabet := by
  obtain ⟨b,x,y⟩ := c
  have d (z : Option Bool) : z ∈ digits := by
    cases z with
    | none => decide
    | some a => cases a <;> decide
  exact List.mem_flatMap.mpr ⟨b,by cases b <;> decide,
    List.mem_flatMap.mpr ⟨x,d x,List.mem_map.mpr ⟨y,d y,rfl⟩⟩⟩

/-- The input alphabet of one instruction has three observations. Equality
of instruction tables is decidable by exhaustive comparison on 54 pairs. -/
def rulesEqual (f g : Option Bool → Ink → Action) : Decidable (f = g) :=
  if h : ∀ b ∈ digits, ∀ c ∈ alphabet, f b c = g b c then
    isTrue (by
      funext b c
      have hb : b ∈ digits := by
        cases b with
        | none => decide
        | some a => cases a <;> decide
      exact h b hb c (covers c))
  else isFalse fun e => h (fun _ _ _ _ => congrFun (congrFun e _) _)

abbrev Rule := Option Bool → Ink → Action

local instance : DecidableEq Rule := rulesEqual

def put (t : Nat → Ink) (j : Nat) (c : Ink) := fun i => if i = j then c else t i

@[simp] theorem put_same (t : Nat → Ink) (j : Nat) : put t j (t j) = t := by
  funext i
  simp [put]
  exact fun e => e ▸ rfl

def advance (s : State) (a : Action) : State :=
  ⟨if a.take then s.rest.tail else s.rest, Transducer.move s.head a.move,
    put s.tape s.head a.write⟩

inductive Prog where
  | atom (r : Rule)
  | reset
  | branch (test yes no : Prog)
  | loop (body : Prog)
  deriving DecidableEq

def pass (b : Bool := true) := Prog.atom fun _ c => {write := c, flag := b}
def seq (x y : Prog) := Prog.branch x y y
def guard (x y : Prog) := Prog.branch x y (pass false)
def stop := pass false

inductive Run (w : Word) (B : Nat) : Prog → State → State → Bool → Word → Prop where
  | atom {r : Rule} {s : State} {a : Action} (h : r s.rest.head? (s.tape s.head) = a)
      (room : (advance s a).head ≤ B) :
      Run w B (.atom r) s (advance s a) a.flag a.emit.toList
  | reset {s : State} : Run w B .reset s {s with rest := w} true []
  | branch {p x y s t u b c v z} (first : Run w B p s t b v)
      (next : Run w B (if b then x else y) t u c z) :
      Run w B (.branch p x y) s u c (v ++ z)
  | done {p s t v} (h : Run w B p s t false v) : Run w B (.loop p) s t false v
  | more {p s t u v z} (h : Run w B p s t true v) (next : Run w B (.loop p) t u false z) :
      Run w B (.loop p) s u false (v ++ z)

variable {w v z : Word} {B : Nat} {s t u : State} {b c : Bool} {p x y : Prog}

theorem yes (h : Run w B p s t true v) (g : Run w B x t u c z) :
    Run w B (.branch p x y) s u c (v ++ z) := .branch h g
theorem no (h : Run w B p s t false v) (g : Run w B y t u c z) :
    Run w B (.branch p x y) s u c (v ++ z) := .branch h g
theorem thenRun (h : Run w B p s t b v) (g : Run w B x t u c z) :
    Run w B (seq p x) s u c (v ++ z) := .branch h (by simpa using g)
theorem proceed (h : Run w B p s t true v) (g : Run w B x t u c z) :
    Run w B (guard p x) s u c (v ++ z) := yes h g

theorem plain {r : Rule} (a : s.head ≤ B)
    (h : r s.rest.head? (s.tape s.head) = {write := s.tape s.head, flag := b}) :
    Run w B (.atom r) s s b [] := by
  have e := Run.atom (w := w) (B := B) (s := s) h a
  simpa [advance,Transducer.move] using e

theorem skip (a : s.head ≤ B) (b : Bool) : Run w B (pass b) s s b [] := plain a rfl

theorem Run.room (g : Run w B p s t b v) (a : s.head ≤ B) : t.head ≤ B := by
  induction g <;> solve | assumption | exact ‹_ → _› a | grind

theorem abort (g : Run w B p s t false v) (a : s.head ≤ B) :
    Run w B (guard p x) s t false v := by
  simpa [guard] using no (x := x) g (skip (g.room a) false)

def blank : Ink := {}
def initial (w : Word) : State := ⟨w,0,fun _ => blank⟩

end ATL.Complexity.Serial
