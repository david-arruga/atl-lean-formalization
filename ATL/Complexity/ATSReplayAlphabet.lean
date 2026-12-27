import ATL.Complexity.ATSReplayPath

/-! Changing the finite alphabet of a stack program. The decoder only
runs on letters in the image of the supplied embedding. All steps keep
the same control and take exactly the same number of transitions. -/
namespace ATL.Complexity.ATSStack
variable {Q K A B : Type} (f : A → B) (g : B → A)

def Op.recode (f : A → B) : Op A → Op B
  | .stay => .stay
  | .pop => .pop
  | .push a => .push (f a)
  | .replace a => .replace (f a)

theorem Op.recode_act (o : Op A) (s : List A) :
    (o.recode f).act (s.map f) = (o.act s).map f := by
  cases o <;> simp [recode,act,List.map_tail]

def State.recode (f : A → B) (x : State Q K A) : State Q K B :=
  ⟨x.control,fun k => (x.stacks k).map f⟩

namespace Program
variable (P : Program Q K A)

def recode (P : Program Q K A) (f : A → B) (g : B → A) : Program Q K B where
  start := P.start
  answer := P.answer
  input k := (P.input k).map (fun h => f ∘ h)
  instruction u c :=
    let a := P.instruction u (fun k => (c k).map g)
    (a.1,fun k => (a.2 k).recode f)

theorem recode_initial (w : List Bool) :
    (P.recode f g).initial w = (P.initial w).recode f := by
  simp only [initial,recode,State.recode]
  congr 1
  funext k
  cases P.input k <;> simp

variable (inv : Function.LeftInverse g f)
include inv

theorem recode_tick (x : State Q K A) :
    (P.recode f g).tick (x.recode f) = (P.tick x).recode f := by
  have eq : (fun k => (tops (x.recode f).stacks k).map g) = tops x.stacks := by
    funext k
    simp only [State.recode,tops,List.head?_map]
    cases (x.stacks k).head? <;> simp [inv _]
  unfold tick
  rw [show (P.recode f g).answer (x.recode f).control = P.answer x.control by rfl]
  cases P.answer x.control with
  | some => rfl
  | none =>
    simp only [recode,eq]
    congr 1
    funext k
    exact Op.recode_act _ _ _

theorem recode_runFrom (x : State Q K A) (t : Nat) :
    (P.recode f g).runFrom (x.recode f) t = (P.runFrom x t).recode f := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,runFrom,ih,recode_tick _ _ P inv]

theorem recode_run (w : List Bool) (t : Nat) :
    (P.recode f g).run w t = (P.run w t).recode f := by
  rw [← runFrom_initial,← runFrom_initial,recode_initial,recode_runFrom _ _ P inv]

end Program
end ATL.Complexity.ATSStack
