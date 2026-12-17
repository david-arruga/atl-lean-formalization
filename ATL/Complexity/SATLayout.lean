import ATL.Complexity.SATMarkSweep

/-! The classifier sees its own physical alphabet. The following
sweep sees its unpacked tracks. Changing the view costs no moves. -/
namespace ATL.Complexity.SATLayout
open SATStamp DecisionLink TickPath Encoding

def inputView : TrackProduct.View 16 SATFlags.space where
  put a z := TrackProduct.pack a (SATPhysical.exchange z)
  get z := let p := TrackProduct.read 16 SATFlags.space z
           (p.1,SATPhysical.exchange p.2)
  law a z := by simp only [TrackProduct.unpack,SATPhysical.twice]

def clear : Tape 16 := fun _ => .blank
theorem classified (x : FormulaInput) :
    TrackProduct.joinTape inputView clear (SATDistinct.output x) =
      board blank (SATPrior.tape x) := by
  funext i
  simp only [board,view,SATPrior.tape,SATVisit.track,SATFlags.board,SATFlags.out,
    TrackProduct.plain,TrackProduct.joinTape,TrackProduct.tape,inputView,clear,
    SATDistinct.output,SATPhysical.physical,SATPhysical.twice]
  rfl

abbrev Letter := Symbol size
def raw (b : Bool) : Letter := TrackProduct.pack (.blank : Symbol 16) (SATPhysical.raw b)

def exchange (z : Letter) : Letter :=
  if z = .input false then raw false else if z = .input true then raw true
  else if z = raw false then .input false else if z = raw true then .input true else z

theorem twice (z : Letter) : exchange (exchange z) = z := by
  by_cases a : z = .input false
  · subst z; rfl
  by_cases b : z = .input true
  · subst z; rfl
  by_cases c : z = raw false
  · subst z; rfl
  by_cases d : z = raw true
  · subst z; rfl
  simp [exchange,a,b,c,d]

def physical (s : Tape size) : Tape size := fun j => exchange (s j)

def start (w : Word) := TrackProduct.joinTape inputView clear (Machine.initialTape w)

theorem initialTape (w : Word) : physical (start w) = Machine.initialTape w := by
  funext i
  simp only [physical,start,TrackProduct.joinTape,inputView,clear,Machine.initialTape]
  split
  · rfl
  cases w[i.toNat]? with
  | none => rfl
  | some b =>
    cases b
    · exact twice (.input false)
    · exact twice (.input true)

variable {n : Nat}
def convert (M : Machine n size) : Machine n size where
  start := M.start
  answer := M.answer
  transition q z :=
    let c := M.transition q (exchange z)
    ⟨c.target,exchange c.write,c.move⟩

def image (x : Config n size) : Config n size := ⟨x.control,x.head,physical x.tape⟩

theorem tick (M : Machine n size) (x : Config n size) :
    (convert M).tick (image x) = image (M.tick x) := by
  simp only [Machine.tick,image,convert,physical,twice]
  split
  · rfl
  · congr 1
    funext j
    simp only [physical]
    split <;> rfl

theorem path {M : Machine n size} {x y : Config n size} {t : Nat} (h : Path M x t y) :
    Path (convert M) (image x) t (image y) := by
  induction h with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick]
    exact ih

theorem call {M : Machine n size} {i j : Int} {t : Nat} {b : Bool} {s v : Tape size}
    (h : Call M i s t b j v) :
    Call (convert M) i (physical s) t b j (physical v) := by
  obtain ⟨q,a,e⟩ := h
  exact ⟨q,path a,e⟩

end ATL.Complexity.SATLayout
