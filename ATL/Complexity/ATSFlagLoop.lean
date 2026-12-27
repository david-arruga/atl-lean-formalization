import ATL.Complexity.ATSFlagProduct

/-! A counted loop for independent word-producing calls.
The bank of sources includes mirrors of the current descending index.
The body sees only fresh copies. Draining all body stacks in parallel
also reverses its distinguished answer into the outer accumulator. -/
namespace ATL.Complexity.ATSRetained.Loop
open Encoding ATSStack ATSPrintIndex
variable {Q K : Type} [Listing K]

inductive Phase (Q : Type)
  | test | save | load | call (q : Q) | drain | done

instance [Listing Q] : Listing (Phase Q) where
  data := [.test,.save,.load,.drain,.done] ++ (Listing.data (A := Q)).map Phase.call
  mem q := by cases q <;> simp [Listing.mem]

inductive Port (K : Type)
  | count | out | src (i : K) | tmp (i : K) | work (i : K)

instance : Listing (Port K) where
  data := [.count,.out] ++ (Listing.data (A := K)).map Port.src ++
    (Listing.data (A := K)).map Port.tmp ++ (Listing.data (A := K)).map Port.work
  mem i := by cases i <;> simp [Listing.mem]

def push : Option Bool → Op Bool
  | none => .stay
  | some b => .push b

def any (s : Column K Bool) := (Listing.data (A := K)).any fun i => (s i).isSome

def machine (P : Program Q K Bool) (index : K → Bool) (out : Option K) :
    Program (Phase Q) (Port K) Bool where
  start := .test
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c := match q with
    | .test =>
      if (c .count).isSome then
        (.save,fun | .count => .pop | .src i => if index i then .pop else .stay | _ => .stay)
      else (.done,fun _ => .stay)
    | .save =>
      if any (fun i => c (.src i)) then
        (.save,fun | .src _ => .pop | .tmp i => push (c (.src i)) | _ => .stay)
      else (.load,fun _ => .stay)
    | .load =>
      if any (fun i => c (.tmp i)) then
        (.load,fun | .tmp _ => .pop | .src i | .work i => push (c (.tmp i)) | _ => .stay)
      else (.call P.start,fun _ => .stay)
    | .call u =>
      if (P.answer u).isSome then (.drain,fun _ => .stay)
      else
        let e := P.instruction u (fun i => c (.work i))
        (.call e.1,fun | .work i => e.2 i | _ => .stay)
    | .drain =>
      if any (fun i => c (.work i)) then
        (.drain,fun | .work _ => .pop | .out => push (out.bind fun i => c (.work i)) | _ => .stay)
      else (.test,fun _ => .stay)
    | .done => (.done,fun _ => .stay)

def atPhase (q : Phase Q) (n : Nat) (r : Word) (s t w : Stacks K Bool) :
    State (Phase Q) (Port K) Bool :=
  ⟨q,fun | .count => unary n | .out => r | .src i => s i | .tmp i => t i | .work i => w i⟩

def nils : Stacks K Bool := fun _ => []
def rev (s : Stacks K Bool) : Stacks K Bool := fun i => (s i).reverse
def rest (s : Stacks K Bool) : Stacks K Bool := fun i => (s i).tail
def move (s t : Stacks K Bool) : Stacks K Bool := fun i => (push (s i).head?).act (t i)
def merge (s t : Stacks K Bool) : Stacks K Bool := fun i => (s i).reverse ++ t i

theorem inactive {s : Stacks K Bool} (h : any (tops s) = false) : s = nils := by
  funext i
  have a : (s i).head?.isSome = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have : any (tops s) = true := List.any_eq_true.mpr ⟨i,Listing.mem _,e⟩
    exact Bool.false_ne_true (h.symm.trans this)
  unfold nils
  simpa using a

section
omit [Listing K]
theorem shorter {s : Stacks K Bool} {l : Nat} (h : Fits s (l+1)) : Fits (rest s) l := by
  intro i
  rw [rest,List.length_tail]
  have := h i
  omega

theorem cancel (s t : Stacks K Bool) : merge (rest s) (move s t) = merge s t := by
  funext i
  simp only [merge,rest,move]
  cases s i <;> simp [push,Op.act]

theorem empty_merge (s : Stacks K Bool) : merge nils s = s := by
  funext i
  rfl

theorem reverse_merge (s : Stacks K Bool) : merge s nils = rev s := by
  funext i
  exact List.append_nil _

end

theorem doneAtZero {s : Stacks K Bool} (h : Fits s 0) : any (tops s) = false := by
  have eq : s = nils := by
    funext i
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h i))
  rw [eq]
  simp [any,tops,nils]

end ATL.Complexity.ATSRetained.Loop
