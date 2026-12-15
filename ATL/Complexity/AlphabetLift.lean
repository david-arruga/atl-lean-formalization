import ATL.Complexity.GapTape
import ATL.Complexity.TapeView

/-! A larger work alphabet preserves old computations tick for tick.
This does not put hidden symbols on the initial input tape. -/
namespace ATL.Complexity.AlphabetLift
open Encoding DecisionLink TickPath GapTape TapeView

variable {a n : Nat} (h : Nat)

def extend (M : Machine n a) : Machine n (a+h) where
  start := M.start
  answer := M.answer
  transition p x :=
    let c := M.transition p ((decode a h x).getD .blank)
    ⟨c.target,visible h c.write,c.move⟩

def up (s : Tape a) : Tape (a+h) := fun j => visible h (s j)
def image (x : Config n a) : Config n (a+h) := ⟨x.control,x.head,up h x.tape⟩

theorem tick (M : Machine n a) (x : Config n a) :
    (extend h M).tick (image h x) = image h (M.tick x) := by
  simp only [Machine.tick,extend,image,up,decode_visible,Option.getD_some]
  split
  · rfl
  · congr 1
    funext j
    simp only [up]
    split <;> rfl

theorem path {M : Machine n a} {x y : Config n a} {t : Nat} (p : Path M x t y) :
    Path (extend h M) (image h x) t (image h y) := by
  induction p with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick]
    exact ih

theorem call {M : Machine n a} {i j : Int} {s v : Tape a} {t : Nat} {b : Bool}
    (p : Call M i s t b j v) :
    Call (extend h M) i (up h s) t b j (up h v) := by
  obtain ⟨q,x,e⟩ := p
  exact ⟨q,path h x,e⟩

theorem initial (w : Word) :
    up h (Machine.initialTape (a := a) w) = Machine.initialTape w := by
  funext i
  simp only [up,Machine.initialTape]
  split
  · rfl
  · cases w[i.toNat]? <;> rfl

theorem window (l : Cells a) : up h (tape l) = tape (l.map (visible h)) := by
  funext i
  simp only [up,tape,List.getElem?_map]
  split
  · rfl
  · cases l[i.toNat]? <;> rfl

end ATL.Complexity.AlphabetLift
