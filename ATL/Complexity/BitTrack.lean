import ATL.Complexity.AlphabetLift

/-! A persistent Boolean track on the same integer tape. Each marked
cell holds both its full simulated symbol and the extra bit. -/
namespace ATL.Complexity.BitTrack
open DecisionLink TickPath Encoding

abbrev Marks := Int → Bool
def clear : Marks := fun _ => false
def set (m : Marks) (i : Int) : Marks := fun j => if j = i then true else m j

def pack (b : Bool) (x : Symbol 9) : Symbol 21 :=
  if b then
    match x with
    | .blank => .work 9
    | .input t => .work (if t then 11 else 10)
    | .work i => .work ⟨12+i.val,by omega⟩
  else GapTape.visible 12 x

def read : Symbol 21 → Bool × Symbol 9
  | .blank => (false,.blank)
  | .input b => (false,.input b)
  | .work i => if h : i.val < 9 then (false,.work ⟨i.val,h⟩)
    else if i.val = 9 then (true,.blank)
    else if i.val < 12 then (true,.input (i.val == 11))
    else (true,.work ⟨i.val-12,by omega⟩)

theorem unpack (b : Bool) (x : Symbol 9) : read (pack b x) = (b,x) := by
  cases b <;> cases x with
  | blank => rfl
  | input c => cases c <;> rfl
  | work i =>
    simp [read,pack,GapTape.visible,show ¬ 12+i.val < 9 by omega,
      show 12+i.val ≠ 9 by omega,show ¬ 12+i.val < 12 by omega]

def tape (m : Marks) (s : Tape 9) : Tape 21 := fun i => pack (m i) (s i)

variable {n : Nat}
def lift (M : Machine n 9) : Machine n 21 where
  start := M.start
  answer := M.answer
  transition p x :=
    let y := read x
    let c := M.transition p y.2
    ⟨c.target,pack y.1 c.write,c.move⟩

def image (m : Marks) (x : Config n 9) : Config n 21 := ⟨x.control,x.head,tape m x.tape⟩

theorem tick (M : Machine n 9) (m : Marks) (x : Config n 9) :
    (lift M).tick (image m x) = image m (M.tick x) := by
  simp only [Machine.tick,lift,image,tape,unpack]
  split
  · rfl
  · congr 1
    funext j
    simp only [tape]
    split
    · subst j; rfl
    · rfl

theorem path {M : Machine n 9} {x y : Config n 9} {t : Nat}
    (m : Marks) (p : Path M x t y) : Path (lift M) (image m x) t (image m y) := by
  induction p with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick]
    exact ih

theorem call {M : Machine n 9} {i j : Int} {s v : Tape 9} {t : Nat} {b : Bool}
    (m : Marks) (p : Call M i s t b j v) :
    Call (lift M) i (tape m s) t b j (tape m v) := by
  obtain ⟨q,x,e⟩ := p
  exact ⟨q,path m x,e⟩

def mark : Machine 2 21 where
  start := 0
  answer p := if p == 0 then none else some true
  transition _ x := ⟨1,pack true (read x).2,.stay⟩

theorem write (m : Marks) (s : Tape 9) (i : Int) :
    Call mark i (tape m s) 1 true i (tape (set m i) s) := by
  have e : mark.tick ⟨0,i,tape m s⟩ = ⟨1,i,tape (set m i) s⟩ := by
    simp [Machine.tick,mark,tape,unpack,Motion.offset]
    funext j
    unfold tape set
    split <;> simp_all
  refine ⟨1,?_,rfl⟩
  rw [← e]
  exact TickPath.step rfl

end ATL.Complexity.BitTrack
