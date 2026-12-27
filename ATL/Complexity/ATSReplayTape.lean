import ATL.Complexity.Machine

/-! A work tape with finite support relative to the head. Only the current
symbol belongs to the control. Each move pops at most one stack and pushes
onto at most one other stack. A missing neighbour denotes a blank. -/
namespace ATL.Complexity.ATSOracleTape

structure Cells (a : Nat) where
  left : List (Symbol a)
  here : Symbol a
  right : List (Symbol a)

namespace Cells
variable {a n : Nat}

def atDepth (xs : List (Symbol a)) (j : Nat) : Symbol a := xs[j]?.getD .blank

def seed (w : List Bool) : Cells a :=
  ⟨[],atDepth (w.map Symbol.input) 0,(w.map Symbol.input).tail⟩

def shift (z : Cells a) (s : Symbol a) : Motion → Cells a
  | .left => ⟨z.left.tail, atDepth z.left 0,s :: z.right⟩
  | .stay => { z with here := s }
  | .right => ⟨s :: z.left,atDepth z.right 0,z.right.tail⟩

/-- All signed positions are covered by these three disjoint clauses.
The unbounded head coordinate occurs only on the specification side. -/
structure Covers (z : Cells a) (c : Config n a) : Prop where
  atHead : z.here = c.tape c.head
  before : ∀ j : Nat, atDepth z.left j = c.tape (c.head - (j+1 : Int))
  after : ∀ j : Nat, atDepth z.right j = c.tape (c.head + (j+1 : Int))

theorem seed_covers (q : Fin n) (w : List Bool) :
    (seed w).Covers (a := a) (n := n) ⟨q,0,Machine.initialTape w⟩ := by
  constructor
  · cases w <;> simp [seed,atDepth,Machine.initialTape]
  · intro j
    simp [seed,atDepth,Machine.initialTape]
  · intro j
    change atDepth (w.map Symbol.input).tail j =
      Machine.initialTape w (0 + (j+1 : Int))
    rw [Int.zero_add]
    unfold atDepth Machine.initialTape
    rw [if_neg (by omega),show ((j:Int) + 1).toNat = j+1 by omega,
      List.getElem?_tail,List.getElem?_map]
    cases w[j+1]? <;> rfl

theorem shift_covers {c : Config n a} {z : Cells a} (h : Covers z c)
    (i : Instruction n a) :
    (z.shift i.write i.move).Covers
      ⟨i.target,c.head+i.move.offset,fun j => if j = c.head then i.write else c.tape j⟩ := by
  cases e : i.move <;> constructor <;> dsimp only [shift] <;> try rw [Motion.offset]
  · rw [if_neg (by omega),h.before]
    congr 1
  · intro j
    rw [if_neg (by omega),show atDepth z.left.tail j = atDepth z.left (j+1) by
      simp only [atDepth,List.getElem?_tail],h.before]
    congr 1
    omega
  · rintro (_|j)
    · rw [if_pos (by omega)]; rfl
    · rw [if_neg (by omega),show atDepth (i.write :: z.right) (j+1) =
        atDepth z.right j by rfl,h.after]
      congr 1
      omega
  · simp
  · intro j
    rw [if_neg (by omega),Int.add_zero,h.before]
  · intro j
    rw [if_neg (by omega),Int.add_zero,h.after]
  · rw [if_neg (by omega),h.after]
    rfl
  · rintro (_|j)
    · rw [if_pos (by omega)]; rfl
    · rw [if_neg (by omega),show atDepth (i.write :: z.left) (j+1) =
        atDepth z.left j by rfl,h.before]
      congr 1
      omega
  · intro j
    rw [if_neg (by omega),show atDepth z.right.tail j = atDepth z.right (j+1) by
      simp only [atDepth,List.getElem?_tail],h.after]
    congr 1
    omega

def width (z : Cells a) := z.left.length + z.right.length

theorem seed_width (w : List Bool) : (seed (a:=a) w).width ≤ w.length := by
  simp [seed,width]

theorem shift_width (z : Cells a) (s : Symbol a) (m : Motion) :
    (z.shift s m).width ≤ z.width + 1 := by
  cases m <;> simp [shift,width] <;> omega

end Cells
end ATL.Complexity.ATSOracleTape
