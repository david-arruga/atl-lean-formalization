import ATL.Complexity.ATSFlagLoopRun

/-! Indexed families of inputs. An index is a mathematical parameter
for the specification, never an extra argument to the transition table.
Only the explicitly wired input columns are visible to the program. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack ATSPrintIndex ATSOracleTape.Setup

structure Context (X : Type) where
  size : X → Nat
  Port : Type
  data : X → Stacks Port Bool
  bound : ∃ d : Nat, ∀ x, Fits (data x) ((size x+2)^d)

variable {X I J K Q : Type} (C : Context X)

def Bank (b : X → Stacks J Bool) : Prop :=
  ∃ (R T : Type) (_ : Listing R) (_ : Listing T) (P : Program R T Bool)
    (link : T → Option C.Port) (ports : J → Option T) (d : Nat), ∀ x, ∃ y,
      P.Path (P.enter link (C.data x)) ((C.size x+2)^d) y ∧
      P.answer y.control = some true ∧ Program.route ports [] y.stacks = b x

abbrev Emit (u : X → Word) := Bank C (fun x (_ : Unit) => u x)
abbrev Num (u : X → Nat) := Emit C (fun x => unary (u x))
abbrev Bit (u : X → Bool) := Emit C (fun x => [u x])

variable {C} {b : X → Stacks J Bool} {z : X → Stacks I Bool}

theorem Bank.route (h : Bank C b) (links : I → Option J) :
    Bank C (fun x => Program.route links [] (b x)) := by
  obtain ⟨R,T,lr,lt,P,link,ports,d,g⟩ := h
  refine ⟨R,T,lr,lt,P,link,fun i => (links i).bind ports,d,fun x => ?_⟩
  obtain ⟨y,a,yes,hb⟩ := g x
  refine ⟨y,a,yes,?_⟩
  dsimp only
  rw [← hb]
  funext i
  simp only [Program.route]
  cases links i <;> rfl

theorem Bank.bind [Listing Q] [Listing K] {e : Nat}
    (h : Bank C b) (D : Program Q K Bool) (wire : K → Option J) (out : I → Option K)
    (path : ∀ x, ∃ t,
      D.Path (D.enter wire (b x)) ((C.size x+2)^e) t ∧
        D.answer t.control = some true ∧ Program.route out [] t.stacks = z x) :
    Bank C z := by
  obtain ⟨R,T,lr,lt,P,link,ports,d,g⟩ := h.route wire
  refine ⟨R ⊕ Q,T ⊕ K,inferInstance,inferInstance,P.join D (fun _ => true) ports,
    Program.mirror ports none link,fun i => (out i).map .inr,max d e+2,fun x => ?_⟩
  obtain ⟨y,a,yes,hb⟩ := g x
  obtain ⟨t,tail,ok,eq⟩ := path x
  unfold Program.enter at tail
  dsimp only at hb
  rw [← hb] at tail
  have p := P.join_continue D (fun _ => true) ports a yes rfl tail
  refine ⟨Program.after R y.stacks t,?_,ok,?_⟩
  · rw [Program.enter_before P link _ D (fun _ => true) ports _ rfl]
    exact p.mono (feed_bound (C.size x) d e)
  · rw [← eq]
    funext i
    simp only [Program.route]
    cases out i <;> rfl

theorem Bank.length (h : Bank C b) :
    ∃ d : Nat, ∀ x, Fits (b x) ((C.size x+2)^d) := by
  obtain ⟨R,T,lr,lt,P,link,ports,d,g⟩ := h
  obtain ⟨e,l⟩ := C.bound
  refine ⟨max e d+2,fun x => ?_⟩
  obtain ⟨y,⟨t,le,eq⟩,_,res⟩ := g x
  have a := runFits P (P.enter link (C.data x)) (routeFits (l x) link) t
  rw [eq] at a
  rw [← res]
  apply routeFits _ ports
  intro i
  exact Nat.le_trans (a i) (Nat.le_trans (by omega) (feed_bound (C.size x) e d))

def nop : Program Bool Unit Bool where
  start := true
  answer := some
  instruction q _ := (q,fun _ => .stay)
  input _ := none

theorem input (C : Context X) (i : Option C.Port) :
    Emit C (fun x => Loop.read i (C.data x)) :=
  ⟨_,_,inferInstance,inferInstance,nop,fun _ => i,some,0,fun _ =>
    ⟨_,⟨0,Nat.zero_le _,rfl⟩,rfl,rfl⟩⟩

end ATL.Complexity.ATSRetained.Family
