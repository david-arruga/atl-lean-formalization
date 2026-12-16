import ATL.Complexity.ResponseShift

/-! A finite product on one head. The common blank is the physical blank.
A view can exchange blank with a symbol computed from the passive cell.
Restoring the viewed tape then restores the entire physical representation. -/
namespace ATL.Complexity.TrackProduct
open DecisionLink TickPath
variable {a b n : Nat}

def size (a b : Nat) := (a+3)*(b+3)

def num : Symbol a → Nat
  | .blank => 0
  | .input false => 1
  | .input true => 2
  | .work i => i.val+3

def sym (a k : Nat) : Symbol a :=
  if k = 0 then .blank else if k = 1 then .input false else
  if k = 2 then .input true else if h : k-3 < a then .work ⟨_,h⟩ else .blank

theorem limit (x : Symbol a) : num x < a+3 := by
  rcases x with _ | (_ | _) | i <;> simp [num] <;> omega

theorem back (x : Symbol a) : sym a (num x) = x := by
  rcases x with _ | (_ | _) | i <;> simp [num,sym]

def pack (x : Symbol a) (y : Symbol b) : Symbol (size a b) :=
  let v := num x + (a+3)*num y
  if v = 0 then .blank else .work ⟨v,by
    have h := Nat.mul_le_mul_left (a+3) (show num y+1 ≤ b+3 from limit y)
    rw [Nat.mul_add,Nat.mul_one] at h
    have := limit x
    unfold size v
    omega⟩

def read (a b : Nat) (z : Symbol (size a b)) : Symbol a × Symbol b :=
  let k := match z with | .work i => i.val | _ => 0
  (sym a (k%(a+3)),sym b (k/(a+3)))

theorem unpack (x : Symbol a) (y : Symbol b) : read a b (pack x y) = (x,y) := by
  let v := num x + (a+3)*num y
  have e : (match pack x y with | .work i => i.val | _ => 0) = v := by
    unfold pack v
    by_cases h : num x + (a+3)*num y = 0
    · rw [if_pos h,h]
    · rw [if_neg h]
  simp only [read,e,v,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (limit x),
    Nat.add_mul_div_left _ _ (by omega : 0 < a+3),Nat.div_eq_of_lt (limit x),
    Nat.zero_add,back]

def tape (s : Tape a) (v : Tape b) : Tape (size a b) := fun j => pack (s j) (v j)

structure View (a b : Nat) where
  put : Symbol a → Symbol b → Symbol (size a b)
  get : Symbol (size a b) → Symbol a × Symbol b
  law : ∀ x y, get (put x y) = (x,y)

def plain (a b : Nat) : View a b := ⟨pack,read a b,unpack⟩

def swap (d y : Symbol b) : Symbol b :=
  if y = d then .blank else if y = .blank then d else y

theorem twice (d y : Symbol b) : swap d (swap d y) = y := by
  unfold swap
  grind

def overlay (f : Symbol a → Symbol b) : View a b where
  put x y := pack x (swap (f x) y)
  get z := let p := read a b z; (p.1,swap (f p.1) p.2)
  law x y := by simp only [unpack,twice]

variable (v : View a b)
def joinTape (s : Tape a) (u : Tape b) : Tape (size a b) := fun j => v.put (s j) (u j)

theorem clean (f : Symbol a → Symbol b) (s : Tape a) :
    joinTape (overlay f) s (fun j => f (s j)) = tape s (fun _ => .blank) := by
  funext j
  simp [joinTape,overlay,swap,tape]

def lift (M : Machine n b) : Machine n (size a b) where
  start := M.start
  answer := M.answer
  transition p z :=
    let x := v.get z
    let cmd := M.transition p x.2
    ⟨cmd.target,v.put x.1 cmd.write,cmd.move⟩

def image (s : Tape a) (x : Config n b) : Config n (size a b) :=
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

end ATL.Complexity.TrackProduct
