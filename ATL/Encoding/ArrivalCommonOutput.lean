import ATL.Encoding.ArrivalCommonTable

/-! Ordinary output cells at nonnegative positions, with the head back
at zero. The first free position tracks the length of the completed
prefix during the forward copy. The rewind reads the blank on its left. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput
open Physical Complexity

def content (x : Word) (j : Int) : Cell :=
  if j < 0 then none else x[j.toNat]?

def located (x : Word) (i : Int) : Physical.Tape := ⟨i,content x⟩

def next (x : Word) := located x x.length

theorem append (x : Word) (b : Bool) :
    move (next x) ⟨some b,.right⟩ = next (x ++ [b]) := by
  simp only [move,next,located,Motion.offset,List.length_append,List.length_cons,
    List.length_nil,Nat.zero_add,Int.natCast_add,Int.natCast_one]
  congr 1
  funext j
  unfold content
  by_cases neg : j < 0
  · erw [if_neg (by omega : j ≠ x.length),if_pos neg,if_pos neg]
  rw [if_neg neg,if_neg neg]
  rcases Int.lt_trichotomy j (x.length : Int) with h|h|h
  · erw [if_neg (by omega : j ≠ x.length),List.getElem?_append_left (by omega)]
  · subst j
    simp
  · erw [if_neg (by omega : j ≠ x.length),List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by simp; omega)]

theorem slide (x : Word) (i : Int) (m : Motion) :
    move (located x i) ⟨Physical.scan (located x i),m⟩ = located x (i+m.offset) := by
  simp only [move,located,Physical.scan]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp
  · erw [if_neg e]

theorem interior (x : Word) (i : Nat) (h : i < x.length) :
    Physical.scan (located x i) = some x[i] := by
  simp [Physical.scan,located,content,h]

theorem origin (x : Word) :
    (located x 0).head = 0 ∧
    (∀ i : Nat, (located x 0).cells i = x[i]?) ∧
    (∀ j : Int, j < 0 ∨ x.length ≤ j → (located x 0).cells j = none) := by
  refine ⟨rfl,fun i => ?_,fun j h => ?_⟩
  · simp [located,content]; omega
  · simp only [located,content]
    split
    · rfl
    · apply List.getElem?_eq_none; omega

inductive PC where
  | copy | rewind | done
  deriving Repr, DecidableEq

structure Pair where
  pc : PC
  source : Physical.Tape
  dest : Physical.Tape

def rule (q : PC) (s d : Cell) : PC × Command × Command :=
  match q with
  | .copy =>
    match s with
    | some b => (.copy,⟨none,.left⟩,⟨some b,.right⟩)
    | none => (.rewind,⟨s,.stay⟩,⟨d,.left⟩)
  | .rewind =>
    if d.isSome then (.rewind,⟨s,.stay⟩,⟨d,.left⟩)
    else (.done,⟨s,.stay⟩,⟨d,.right⟩)
  | .done => (.done,⟨s,.stay⟩,⟨d,.stay⟩)

def step (x : Pair) : Pair :=
  let z := rule x.pc (Physical.scan x.source) (Physical.scan x.dest)
  ⟨z.1,move x.source z.2.1,move x.dest z.2.2⟩

def run : Nat → Pair → Pair
  | 0,x => x
  | n+1,x => run n (step x)

theorem add (m n : Nat) (x : Pair) : run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,ih]; rfl

theorem copy (x y : Word) :
    run x.length ⟨.copy,place x,next y⟩ =
      ⟨.copy,place [],next (y ++ x)⟩ := by
  induction x generalizing y with
  | nil => simp [run]
  | cons b x ih =>
    rw [List.length_cons,run,step,Physical.top,List.head?_cons,rule]
    dsimp only
    rw [Physical.pop,append,ih,List.append_assoc,List.singleton_append]

theorem rewind (x : Word) (n : Nat) (h : n ≤ x.length) :
    run n ⟨.rewind,place [],located x ((n : Int)-1)⟩ =
      ⟨.rewind,place [],located x (-1)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.natCast_succ,Int.add_sub_cancel,run,step]
    have g := interior x n h
    have e : (Physical.scan (located x n)).isSome = true := by rw [g]; rfl
    simp only [rule,e,if_true,stay,slide,Motion.offset]
    exact ih (by omega)

end ATL.Encoding.Listed.Forward.Common.LinearOutput
