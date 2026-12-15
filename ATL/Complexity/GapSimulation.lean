import ATL.Complexity.GapMotion

/-! Live paths transfer with a multiplicative bound on ticks.
The simulated machine cannot inspect the hidden symbols. -/
namespace ATL.Complexity.GapSimulation
open DecisionLink TickPath GapTape GapControl

variable {a h n : Nat} {M : Machine n a} (g : Gap h)

def image (x : Config n a) : Config (n+(n+n)) (a+h) :=
  ⟨base x.control,addr g x.head,expand g x.tape⟩

theorem tick (x : Config n a) (live : M.answer x.control = none) :
    ∃ t ≤ g.width+2, Path (sim M h) (image g x) t (image g (M.tick x)) := by
  let c := M.transition x.control (x.tape x.head)
  let s := fun j => if j = x.head then c.write else x.tape j
  have act : (sim M h).answer (image g x).control = none := (GapControl.answer M _ h).trans live
  have cmd : (sim M h).transition (base x.control) (expand g x.tape (addr g x.head)) =
      launch h c := by simp [sim,base,outside,c]
  have eq : (sim M h).tick (image g x) =
      ⟨seek c.target c.move,addr g x.head+c.move.offset,expand g s⟩ := by
    rw [Machine.tick,act]
    simp only [image,cmd,launch,update,s]
  have b := TickPath.step act
  rw [eq] at b
  obtain ⟨t,le,p⟩ := GapMotion.move M g c.target s x.head c.move
  rw [Machine.tick,live]
  exact ⟨1+t,by omega,join b p⟩

theorem path {x y : Config n a} {t : Nat} (p : Path M x t y) :
    ∃ u ≤ t*(g.width+2), Path (sim M h) (image g x) u (image g y) := by
  induction p with
  | refl => exact ⟨0,Nat.zero_le _,.refl _⟩
  | cons live _ ih =>
    obtain ⟨u,le,b⟩ := ih
    obtain ⟨v,l,c⟩ := tick g _ live
    rw [Nat.succ_mul]
    exact ⟨v+u,by omega,join c b⟩

theorem call {i j : Int} {s v : Tape a} {t : Nat} {b : Bool} (p : Call M i s t b j v) :
    ∃ u ≤ t*(g.width+2),
      Call (sim M h) (addr g i) (expand g s) u b (addr g j) (expand g v) := by
  obtain ⟨q,p,e⟩ := p
  obtain ⟨u,le,x⟩ := path g p
  exact ⟨u,le,_,x,(GapControl.answer M q h).trans e⟩

end ATL.Complexity.GapSimulation
