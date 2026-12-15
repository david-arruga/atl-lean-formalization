import ATL.Complexity.RowSample

/-! A passive three-valued track for a six-symbol reader. It retains
both ordinary instruction starts and the distinct atom fence. -/
namespace ATL.Complexity.PrefixTrack
open DecisionLink TickPath

def pack (m : Fin 3) (x : Symbol 3) : Symbol 21 :=
  if m == 0 then GapTape.visible 18 x
  else if m == 1 then
    match x with
    | .blank => .work 9
    | .input b => .work (if b then 11 else 10)
    | .work i => .work ⟨12+i.val,by omega⟩
  else
    match x with
    | .blank => .work 4
    | .input b => .work (if b then 6 else 5)
    | .work i => .work ⟨15+i.val,by omega⟩

def read : Symbol 21 → Fin 3 × Symbol 3
  | .blank => (0,.blank)
  | .input b => (0,.input b)
  | .work i =>
    match i.val with
    | 0 => (0,.work 0)
    | 1 => (0,.work 1)
    | 2 => (0,.work 2)
    | 4 => (2,.blank)
    | 5 => (2,.input false)
    | 6 => (2,.input true)
    | 9 => (1,.blank)
    | 10 => (1,.input false)
    | 11 => (1,.input true)
    | 12 => (1,.work 0)
    | 13 => (1,.work 1)
    | 14 => (1,.work 2)
    | 15 => (2,.work 0)
    | 16 => (2,.work 1)
    | 17 => (2,.work 2)
    | _ => (0,.blank)

theorem unpack (m : Fin 3) (x : Symbol 3) : read (pack m x) = (m,x) := by
  cases x with
  | blank => revert m; decide
  | input b => revert m b; decide
  | work i => revert m i; decide

def view (s : Tape 21) : Tape 3 := fun i => (read (s i)).2
def Valid (s : Tape 21) := ∀ i, pack (read (s i)).1 (read (s i)).2 = s i

variable {n : Nat}
def lift (M : Machine n 3) : Machine n 21 where
  start := M.start
  answer := M.answer
  transition p x :=
    let y := read x
    let c := M.transition p y.2
    ⟨c.target,pack y.1 c.write,c.move⟩

def image (s : Tape 21) (x : Config n 3) : Config n 21 :=
  ⟨x.control,x.head,fun i => pack (read (s i)).1 (x.tape i)⟩

theorem tick (M : Machine n 3) (s : Tape 21) (x : Config n 3) :
    (lift M).tick (image s x) = image s (M.tick x) := by
  simp only [Machine.tick,lift,image,unpack]
  split
  · rfl
  · congr 1
    funext j
    dsimp only
    split
    · subst j; rfl
    · rfl

theorem path {M : Machine n 3} {x y : Config n 3} {t : Nat}
    (s : Tape 21) (p : Path M x t y) : Path (lift M) (image s x) t (image s y) := by
  induction p with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick]
    exact ih

theorem call {M : Machine n 3} {i j : Int} {t : Nat} {b : Bool} (s : Tape 21)
    (ok : Valid s) (p : Call M i (view s) t b j (view s)) :
    Call (lift M) i s t b j s := by
  obtain ⟨q,h,e⟩ := p
  have z := path s h
  simp only [image,view,ok _] at z
  exact ⟨q,z,e⟩

end ATL.Complexity.PrefixTrack
