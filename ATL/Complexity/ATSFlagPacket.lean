import ATL.Complexity.ATSFlagAccessPath

/-! Framing a computed word costs two commands per bit and one
terminator before reversal. Count the bits on a separate port. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack ATSFlagScan
open ATSPrintIndex (unary)
namespace Packet

inductive Q | test | send | done
instance : Listing Q where
  data := [.test,.send,.done]
  mem i := by cases i <;> simp
open Access (K)

def table : Program Q K Bool where
  start := .test
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c := match q with
    | .test =>
      if (c .src).isSome then (.send,fun | .src => .stay | _ => .push true)
      else (.done,fun | .out => .push false | _ => .stay)
    | .send => (.test,fun | .src => .pop | .offset => .stay | .out => Loop.push (c .src))
    | .done => (.done,fun _ => .stay)

def pos (q : Q) (w : Word) (n : Nat) (r : Word) : State Q K Bool :=
  ⟨q,fun | .src => w | .offset => unary n | .out => r⟩

theorem path (w : Word) (n : Nat) (r : Word) :
    table.Path (pos .test w n r) (2*w.length+1)
      (pos .done [] (n+w.length) ((flags w).reverse ++ r)) := by
  induction w generalizing n r with
  | nil => exact .step (congrArg (State.mk Q.done) (by funext k; cases k <;> rfl))
  | cons b w ih =>
    have u : table.Path (pos .test (b::w) n r) 1 (pos .send (b::w) (n+1) (true::r)) :=
      .step (congrArg (State.mk Q.send) (by funext k; cases k <;> rfl))
    have v : table.Path (pos .send (b::w) (n+1) (true::r)) 1
        (pos .test w (n+1) (b::true::r)) :=
      .step (congrArg (State.mk Q.test) (by funext k; cases k <;> rfl))
    rw [show flags (b::w) = true :: b :: flags w by rfl,List.length_cons,
      show n+(w.length+1) = n+1+w.length by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((u.trans v).trans (ih _ _)).mono (by omega)

def link : K → Option Unit
  | .src => some ()
  | _ => none

variable {X : Type} {C : Context X} {u : X → Word}

theorem produce (a : Emit C u) (k : K) :
    Emit C (fun x => (pos .done [] (u x).length (flags (u x)).reverse).stacks k) := by
  apply a.pass table link k 2 1
  intro x l fit
  have eq : table.enter link (fun _ : Unit => u x) = pos .test (u x) 0 [] := by
    unfold Program.enter pos
    congr 1
    funext j
    cases j <;> rfl
  have p := path (u x) 0 []
  have f : (u x).length ≤ l := fit ()
  rw [List.append_nil,Nat.zero_add] at p
  rw [eq,Nat.pow_one]
  exact ⟨_,p.mono (by omega),rfl,rfl⟩

end Packet

variable {X : Type} {C : Context X} {u : X → Word}

theorem size (a : Emit C u) : Num C (fun x => (u x).length) :=
  Packet.produce a .offset

theorem frame (a : Emit C u) : Emit C (fun x => flags (u x)) := by
  have h : Emit C (fun x => (flags (u x)).reverse) := Packet.produce a .out
  simpa only [List.reverse_reverse] using reverse h

end ATL.Complexity.ATSRetained.Family
