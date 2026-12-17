import ATL.Complexity.SATChildClock

/-! Relabel a finite alphabet without charging a tape traversal.
Unpaired symbols are fixed so the relabeling also handles arbitrary
scratch writes by the row test. -/
namespace ATL.Complexity.SATPairLayout
open DecisionLink TickPath SATCanvas SATChildView

variable {a n : Nat} (f : Symbol a → Symbol a)

def relabel (M : Machine n a) : Machine n a where
  start := M.start
  answer := M.answer
  transition q z :=
    let c := M.transition q (f z)
    ⟨c.target,f c.write,c.move⟩

def image (s : Tape a) : Tape a := fun i => f (s i)
def config (x : Config n a) : Config n a := ⟨x.control,x.head,image f x.tape⟩

variable (inv : ∀ z, f (f z) = z)
include inv

theorem tick (M : Machine n a) (x : Config n a) :
    (relabel f M).tick (config f x) = config f (M.tick x) := by
  simp only [Machine.tick,config,relabel,image,inv]
  split
  · rfl
  · congr 1
    funext j
    simp only [image]
    split <;> rfl

theorem path {M : Machine n a} {x y : Config n a} {t : Nat} (h : Path M x t y) :
    Path (relabel f M) (config f x) t (config f y) := by
  induction h with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick f inv]
    exact ih

theorem call {M : Machine n a} {i j : Int} {t : Nat} {b : Bool} {s v : Tape a}
    (h : Call M i s t b j v) :
    Call (relabel f M) i (image f s) t b j (image f v) := by
  obtain ⟨q,h,e⟩ := h
  exact ⟨q,path f inv h,e⟩

omit inv
abbrev Letter := Symbol SATChildView.width
def empty : Tape space := fun _ => .blank
def outer (s : Tape space) := pairTape empty s

def transpose (z : Letter) : Letter :=
  let p := TrackProduct.read space space z
  if TrackProduct.pack p.1 p.2 = z then TrackProduct.pack p.2 p.1 else z

theorem swap (u v : Symbol space) :
    transpose (TrackProduct.pack u v) = TrackProduct.pack v u := by
  simp [transpose,TrackProduct.unpack]

theorem twice (z : Letter) : transpose (transpose z) = z := by
  generalize e : TrackProduct.read space space z = p
  by_cases h : TrackProduct.pack p.1 p.2 = z
  · rw [← h,swap,swap]
  · have eq : transpose z = z := by simp [transpose,e,h]
    rw [eq,eq]

theorem orient (s : Tape space) : image transpose (SATChildView.clean s) = outer s := by
  funext i
  rw [image,SATChildView.clean,TrackProduct.tape,swap]
  change _ = TrackProduct.pack (.blank : Symbol space)
    (TrackProduct.swap (seed .blank) (s i))
  have e : seed .blank = .blank := by rfl
  rw [e]
  cases s i <;> rfl

end ATL.Complexity.SATPairLayout
