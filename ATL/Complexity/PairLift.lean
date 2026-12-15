import ATL.Complexity.MaskRound

/-! A machine on either counter can retain the other counter and
every mask bit. The head and all live tick counts are shared. -/
namespace ATL.Complexity.PairLift
open DecisionLink TickPath WidthControl PairCell

def put (rhs b : Bool) (x y : Cell3) := if rhs then pack b y x else pack b x y
def get (rhs : Bool) (z : Cell) :=
  let (b,x,y) := read z
  if rhs then (b,y,x) else (b,x,y)

theorem inverse (rhs b : Bool) (x y : Cell3) :
    get rhs (put rhs b x y) = (b,x,y) := by
  cases rhs <;> simp [get,put,unpack]

def joined (rhs : Bool) (m : Bits) (v s : Tape 3) : Tape 72 :=
  fun i => put rhs (m i) (s i) (v i)

variable {n : Nat} (rhs : Bool)

def lift (M : Machine n 3) : Machine n 72 where
  start := M.start
  answer := M.answer
  transition p z :=
    let (b,x,y) := get rhs z
    let cmd := M.transition p x
    ⟨cmd.target,put rhs b cmd.write y,cmd.move⟩

def image (m : Bits) (v : Tape 3) (x : Config n 3) : Config n 72 :=
  ⟨x.control,x.head,joined rhs m v x.tape⟩

theorem tick (M : Machine n 3) (m : Bits) (v : Tape 3) (x : Config n 3) :
    (lift rhs M).tick (image rhs m v x) = image rhs m v (M.tick x) := by
  simp only [Machine.tick,lift,image,joined,inverse]
  split
  · rfl
  · congr 1
    funext j
    simp only [joined]
    split
    · subst j; rfl
    · rfl

theorem path {M : Machine n 3} {x y : Config n 3} {t : Nat}
    (m : Bits) (v : Tape 3) (p : Path M x t y) :
    Path (lift rhs M) (image rhs m v x) t (image rhs m v y) := by
  induction p with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick]
    exact ih

theorem call {M : Machine n 3} {i j : Int} {s w : Tape 3} {t : Nat} {b : Bool}
    (m : Bits) (v : Tape 3) (p : Call M i s t b j w) :
    Call (lift rhs M) i (joined rhs m v s) t b j (joined rhs m v w) := by
  obtain ⟨q,x,e⟩ := p
  exact ⟨q,path rhs m v x,e⟩

end ATL.Complexity.PairLift
