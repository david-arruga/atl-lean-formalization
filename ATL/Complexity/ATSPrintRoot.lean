import ATL.Complexity.ATSReplayWiring
import ATL.Complexity.ATSStackListing

/-! Transform a unary rectangle of size m times p into m times (p-1)
plus two. The period counter alternates between two stacks. The first
unit of each group is consumed silently. Every further unit contributes
one mark to the output, followed by two final marks at termination. -/
namespace ATL.Complexity.ATSPrintRoot
open ATSStack

def unary (n : Nat) : List Bool := List.replicate n true

inductive Track
  | size | period | spare | result
  deriving DecidableEq

instance : Listing Track where
  data := [.size,.period,.spare,.result]
  mem x := by cases x <;> simp

inductive Control
  | first (rev : Bool)
  | rest (rev : Bool)
  | extra
  | done
  deriving DecidableEq

instance : Listing Control where
  data := [.first false,.first true,.rest false,.rest true,.extra,.done]
  mem x := by
    cases x with
    | first b | rest b => cases b <;> simp
    | _ => simp

def move (rev print : Bool) : Edits Track Bool
  | .size => .pop
  | .period => if rev then .push true else .pop
  | .spare => if rev then .pop else .push true
  | .result => if print then .push true else .stay

def addOne : Edits Track Bool
  | .result => .push true
  | _ => .stay

def program : Program Control Track Bool where
  start := .first false
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c := match q with
    | .first b =>
      if (c .size).isSome then (.rest b,move b false) else (.extra,addOne)
    | .rest b =>
      if (c (if b then .spare else .period)).isSome then (.rest b,move b true)
      else (.first (!b),fun _ => .stay)
    | .extra => (.done,addOne)
    | .done => (.done,fun _ => .stay)

def memory (rev : Bool) (n i j r : Nat) : Stacks Track Bool
  | .size => unary n
  | .period => unary (if rev then j else i)
  | .spare => unary (if rev then i else j)
  | .result => unary r

def beginAt (b : Bool) (n p r : Nat) : State Control Track Bool :=
  ⟨.first b,memory b n p 0 r⟩

def middle (b : Bool) (n i j r : Nat) : State Control Track Bool :=
  ⟨.rest b,memory b n i j r⟩

theorem first_tick (b : Bool) (n i r : Nat) :
    program.tick (beginAt b (n+1) (i+1) r) = middle b n i 1 r := by
  cases b <;>
    simp [Program.tick,program,beginAt,middle,tops,memory,unary,List.replicate_succ] <;>
    funext k <;> cases k <;>
    simp [edit,move,Op.act,memory,unary,List.replicate_succ]

theorem rest_tick (b : Bool) (n i j r : Nat) :
    program.tick (middle b (n+1) (i+1) j r) = middle b n i (j+1) (r+1) := by
  cases b <;>
    simp [Program.tick,program,middle,tops,memory,unary,List.replicate_succ] <;>
    funext k <;> cases k <;>
    simp [edit,move,Op.act,memory,unary,List.replicate_succ]

theorem swap_tick (b : Bool) (n j r : Nat) :
    program.tick (middle b n 0 j r) = beginAt (!b) n j r := by
  cases b <;>
    simp [Program.tick,program,beginAt,middle,tops,memory,unary] <;>
    funext k <;> cases k <;> rfl

theorem rest_path (b : Bool) (n i j r : Nat) :
    program.Path (middle b (n+i) i j r) (i+1) (beginAt (!b) n (j+i) (r+i)) := by
  induction i generalizing j r with
  | zero => exact Program.Path.step (swap_tick b n j r)
  | succ i ih =>
    have h := (Program.Path.step (rest_tick b (n+i) i j r)).trans (ih (j+1) (r+1))
    rw [show j+1+i = j+(i+1) by omega,show r+1+i = r+(i+1) by omega,
      show 1+(i+1) = i+1+1 by omega] at h
    exact h

theorem group (b : Bool) (n p r : Nat) (hp : 0 < p) :
    program.Path (beginAt b (n+p) p r) (p+1) (beginAt (!b) n p (r+(p-1))) := by
  cases p with
  | zero => omega
  | succ i =>
    have h := (Program.Path.step (first_tick b (n+i) i r)).trans (rest_path b n i 1 r)
    rw [show 1+i = i+1 by omega,show 1+(i+1) = i+1+1 by omega] at h
    exact h

theorem groups (b : Bool) (m p r : Nat) (hp : 0 < p) :
    ∃ c, program.Path (beginAt b (m*p) p r) (2*(m*p))
      (beginAt c 0 p (r+m*(p-1))) := by
  induction m generalizing b r with
  | zero =>
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    exact ⟨b,Program.Path.refl _⟩
  | succ m ih =>
    obtain ⟨c,h⟩ := ih (!b) (r+(p-1))
    have v := (group b (m*p) p r hp).trans h
    rw [Nat.succ_mul m p,Nat.succ_mul m (p-1),show r+(m*(p-1)+(p-1)) = r+(p-1)+m*(p-1) by omega]
    exact ⟨c,v.mono (by omega)⟩

theorem finish (b : Bool) (p r : Nat) :
    program.Path (beginAt b 0 p r) 2 ⟨.done,memory b 0 p 0 (r+2)⟩ := by
  refine ⟨2,Nat.le_refl _,?_⟩
  simp [Program.runFrom,Program.tick,program,beginAt,tops,memory,unary]
  funext k
  cases k <;> simp [edit,addOne,Op.act,memory,unary,List.replicate_succ]

theorem path (m p : Nat) (hp : 0 < p) (x : Stacks Track Bool)
    (a : x .size = unary (m*p)) (b : x .period = unary p)
    (c : x .spare = []) (d : x .result = []) :
    ∃ y, program.Path ⟨program.start,x⟩ (2*(m*p)+4) y ∧
      program.answer y.control = some true ∧ y.stacks .result = unary (m*(p-1)+2) := by
  have eq : x = memory false (m*p) p 0 0 := by
    funext k
    cases k
    · exact a
    · exact b
    · exact c
    · exact d
  rw [eq]
  obtain ⟨f,h⟩ := groups false m p 0 hp
  rw [Nat.zero_add] at h
  exact ⟨_,(h.trans (finish f p _)).mono (by omega),rfl,rfl⟩

theorem enter {K : Type} (wire : Track → Option K) (s : Stacks K Bool) (m p : Nat)
    (hp : 0 < p) (a : Program.route wire [] s .size = unary (m*p))
    (b : Program.route wire [] s .period = unary p) (c : Program.route wire [] s .spare = [])
    (d : Program.route wire [] s .result = []) :
    ∃ y, program.Path (program.enter wire s) (2*(m*p)+4) y ∧
      program.answer y.control = some true ∧ y.stacks .result = unary (m*(p-1)+2) :=
  path m p hp _ a b c d

end ATL.Complexity.ATSPrintRoot
