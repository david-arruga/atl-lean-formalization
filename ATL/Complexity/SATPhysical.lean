import ATL.Complexity.SATFlags

/-! Give the all-clear representation of input bits their ordinary
physical symbols. This finite alphabet permutation costs no tape ticks. -/
namespace ATL.Complexity.SATPhysical
open SATFlags SATTracks DecisionLink TickPath Encoding

abbrev Letter := Symbol space
def raw (b : Bool) : Letter :=
  TrackProduct.pack (.blank : Symbol 0)
    (TrackProduct.pack (.blank : Symbol 16)
      (TrackProduct.pack (.blank : Symbol 16) (.input b : Symbol 21)))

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

def physical (s : Tape space) : Tape space := fun j => exchange (s j)

theorem initialTape (w : Word) :
    physical (board blank (Machine.initialTape w)) = Machine.initialTape w := by
  funext i
  simp only [physical,board,TrackProduct.tape,SATFresh.clean,box,SATPins.store,
    Machine.initialTape]
  split
  · rfl
  cases w[i.toNat]? with
  | none => rfl
  | some b =>
    change exchange (raw b) = .input b
    cases b
    · exact twice (.input false)
    · exact twice (.input true)

variable {n : Nat}
def convert (M : Machine n space) : Machine n space where
  start := M.start
  answer := M.answer
  transition q z :=
    let c := M.transition q (exchange z)
    ⟨c.target,exchange c.write,c.move⟩

def image (x : Config n space) : Config n space := ⟨x.control,x.head,physical x.tape⟩

theorem tick (M : Machine n space) (x : Config n space) :
    (convert M).tick (image x) = image (M.tick x) := by
  simp only [Machine.tick,image,convert,physical,twice]
  split
  · rfl
  · congr 1
    funext j
    simp only [physical]
    split <;> rfl

theorem path {M : Machine n space} {x y : Config n space} {t : Nat} (h : Path M x t y) :
    Path (convert M) (image x) t (image y) := by
  induction h with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick]
    exact ih

theorem call {M : Machine n space} {i j : Int} {t : Nat} {b : Bool} {s v : Tape space}
    (h : Call M i s t b j v) :
    Call (convert M) i (physical s) t b j (physical v) := by
  obtain ⟨q,a,e⟩ := h
  exact ⟨q,path a,e⟩

end ATL.Complexity.SATPhysical
