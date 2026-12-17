import ATL.Complexity.SATAdapterGuard

/-! A reversible embedding of an active tape and a passive tape
into an existing alphabet preserves every machine transition. -/
namespace ATL.Complexity.SATAdapterCodec
open DecisionLink TickPath TrackProduct

structure Code (a b c : Nat) where
  put : Symbol a → Symbol b → Symbol c
  get : Symbol c → Symbol a × Symbol b
  law : ∀ x y, get (put x y) = (x,y)

variable {a b c n : Nat} (v : Code a b c)
def joinTape (s : Tape a) (u : Tape b) : Tape c := fun j => v.put (s j) (u j)

def lift (M : Machine n b) : Machine n c where
  start := M.start
  answer := M.answer
  transition p z :=
    let x := v.get z
    let cmd := M.transition p x.2
    ⟨cmd.target,v.put x.1 cmd.write,cmd.move⟩

def image (s : Tape a) (x : Config n b) : Config n c :=
  ⟨x.control,x.head,joinTape v s x.tape⟩

theorem tick (M : Machine n b) (s : Tape a) (x : Config n b) :
    (lift v M).tick (image v s x) = image v s (M.tick x) := by
  simp only [Machine.tick,lift,image,joinTape,v.law]
  split
  · rfl
  · congr 1
    funext j
    simp only [joinTape]
    split
    · subst j; rfl
    · rfl

theorem path {M : Machine n b} {x y : Config n b} {t : Nat}
    (s : Tape a) (p : Path M x t y) : Path (lift v M) (image v s x) t (image v s y) := by
  induction p with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick]
    exact ih

theorem call {M : Machine n b} {i j : Int} {u w : Tape b} {t : Nat} {ans : Bool}
    (s : Tape a) (p : Call M i u t ans j w) :
    Call (lift v M) i (joinTape v s u) t ans j (joinTape v s w) := by
  obtain ⟨q,x,e⟩ := p
  exact ⟨q,path v s x,e⟩

def expand (c : Nat) (x : Symbol a) : Symbol c := sym c (num x)
theorem shrink (le : a ≤ c) (x : Symbol a) : expand a (expand c x) = x := by
  have h : num (expand c x) = num x := by
    rcases x with _ | (_ | _) | i <;> try rfl
    have lt : i.val < c := Nat.lt_of_lt_of_le i.isLt le
    simp [expand,num,sym,lt]
  rw [expand,h,back]

def wide (h : size a b ≤ c) : Code a b c where
  put x y := expand c (pack x y)
  get z := TrackProduct.read a b (expand (size a b) z)
  law x y := by rw [shrink h,unpack]

end ATL.Complexity.SATAdapterCodec
