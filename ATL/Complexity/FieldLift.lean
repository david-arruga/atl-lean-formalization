import ATL.Complexity.FieldCell

/-! Lift existing lookup calls with every auxiliary component preserved. -/
namespace ATL.Complexity.FieldLift
open DecisionLink TickPath FieldCell

variable {n : Nat}
def lift (M : Machine n 21) : Machine n 864 where
  start := M.start
  answer := M.answer
  transition p x :=
    let y := read x
    let c := M.transition p y.2
    ⟨c.target,pack y.1 c.write,c.move⟩

def image (m : Layer) (x : Config n 21) : Config n 864 := ⟨x.control,x.head,tape m x.tape⟩

theorem tick (M : Machine n 21) (m : Layer) (x : Config n 21) :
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

theorem path {M : Machine n 21} {x y : Config n 21} {t : Nat}
    (m : Layer) (p : Path M x t y) : Path (lift M) (image m x) t (image m y) := by
  induction p with
  | refl => exact .refl _
  | cons live _ ih =>
    refine .cons live ?_
    rw [tick]
    exact ih

theorem call {M : Machine n 21} {i j : Int} {s v : Tape 21} {t : Nat} {b : Bool}
    (m : Layer) (p : Call M i s t b j v) :
    Call (lift M) i (tape m s) t b j (tape m v) := by
  obtain ⟨q,x,e⟩ := p
  exact ⟨q,path m x,e⟩

theorem write {M : Machine n 864} {s v : Tape 864} {i : Int} {p q : Fin n} {m : Motion}
    (live : M.answer p = none)
    (cmd : M.transition p (s i) = ⟨q,v i,m⟩)
    (rest : ∀ j, j ≠ i → v j = s j) :
    Path M ⟨p,i,s⟩ 1 ⟨q,i+m.offset,v⟩ := by
  have e : M.tick ⟨p,i,s⟩ = ⟨q,i+m.offset,v⟩ := by
    simp only [Machine.tick,live,cmd]
    congr 1
    funext j
    split
    · subst j; rfl
    · exact (rest j (by assumption)).symm
  rw [← e]
  exact step live

end ATL.Complexity.FieldLift
