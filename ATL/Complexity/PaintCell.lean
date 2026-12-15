import ATL.Complexity.MenuGeometry

/-! A sweep from the last delimiter to the next unvisited delimiter.
The first pass inks the reply delimiter. The second removes the ink. -/
namespace ATL.Complexity.PaintCell
open PairCell WidthPass CountControl MenuCarry DecisionLink TickPath

def mark (b : Bool) : WidthControl.Cell3 := if b then spent else zero
def turn (more : Bool) : Fin 6 := if more then 2 else 3
def done (more : Bool) : Fin 6 := if more then 4 else 5

def machine (undo bit : Bool) : Machine 6 72 where
  start := 0
  answer p := if p.val < 4 then none else some (p == 4)
  transition p z :=
    let (_,x,y) := read z
    match p.val with
    | 0 => if x == zero && y == mark undo then ⟨1,pack bit zero (mark (!undo)),.left⟩
      else ⟨0,z,.left⟩
    | 1 => if x == one then ⟨1,z,.left⟩ else ⟨turn (x == zero),z,.right⟩
    | _ => if x == stopCell then ⟨done (p == 2),z,.left⟩ else ⟨p,z,.right⟩

def overlay (undo : Bool) (m t : Bits) (v : Tape 3) (base top cut : Int) (s : Tape 3) : Tape 72 :=
  fun j => if v j = zero ∧ base < j ∧ j ≤ top then
    if cut < j then pack (t j) (s j) (mark (!undo))
    else pack (m j) (s j) (mark undo)
  else pack (m j) (s j) (v j)

theorem projection (du : Bool) (m t : Bits) (v : Tape 3) (base top cut : Int) (s : Tape 3) (j : Int) :
    (read (overlay du m t v base top cut s j)).2.1 = s j := by
  unfold overlay
  split <;> try split
  all_goals rw [unpack]

variable (du : Bool) (m t : Bits) (v : Tape 3) (base top i j : Int) (s : Tape 3)

theorem write (atS : s i = zero) (atV : v i = zero) (lo : base < i) (le : i ≤ top) (lt : j < i)
    (gap : ∀ a, j < a → a < i → v a = one) :
    Path (machine du (t i)) ⟨0,i,overlay du m t v base top i s⟩ 1
      ⟨1,i-1,overlay du m t v base top j s⟩ := by
  have e : (machine du (t i)).tick ⟨0,i,overlay du m t v base top i s⟩ =
      ⟨1,i-1,overlay du m t v base top j s⟩ := by
    have old : overlay du m t v base top i s i = pack (m i) zero (mark du) := by
      simp [overlay,atS,atV,lo,le]
    simp +decide only [Machine.tick,machine,old,unpack,beq_self_eq_true,Bool.and_self,if_true,
      Motion.offset,Fin.val_zero,Int.sub_eq_add_neg]
    congr 1
    funext a
    by_cases h : a = i
    · subst a; simp [overlay,atS,atV,lo,lt,le]
    rw [if_neg h]
    unfold overlay
    split
    · rename_i av
      have ne : ¬ (j < a ∧ a < i) := by
        intro z
        have := gap a z.1 z.2
        rw [av.1] at this
        contradiction
      split <;> split <;> first | rfl | omega
    · rfl
  rw [← e]
  exact step rfl

end ATL.Complexity.PaintCell
