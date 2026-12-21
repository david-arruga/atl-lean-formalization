import ATL.Encoding.ListedProjectTotal

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader
open Forward Stack
variable {k p q : Nat}

/-! Increasing input positions from zero. Copy in reverse order onto
the source stack. The output will occupy cells 1 through its length. -/
inductive Mode where
  | seek | copy | write (b : Bool) | active
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  input : Physical.Tape
  body : Model.System

def atHead (w : Word) (i : Int) : Physical.Tape :=
  ⟨i,fun j => if j < 0 then none else w[j.toNat]?⟩

def replace (s : Model.System) (t : Physical.Tape) : Model.System :=
  {s with tapes := {s.tapes with field := t}}

def tick (s : State) : State :=
  let c := s.input
  let t := s.body.tapes.field
  match s.pc with
  | .seek => match Physical.scan c with
    | some _ => ⟨.seek,{c with head := c.head+1},s.body⟩
    | none => ⟨.copy,{c with head := c.head-1},s.body⟩
  | .copy => match Physical.scan c with
    | some b => ⟨.write b,{c with head := c.head-1},
        replace s.body (Physical.move t ⟨Physical.scan t,.right⟩)⟩
    | none => ⟨.active,c,s.body⟩
  | .write b => ⟨.copy,c,replace s.body (Physical.move t ⟨some b,.stay⟩)⟩
  | .active => ⟨.active,c,pulse s.body⟩

def run : Nat → State → State
  | 0,s => s
  | n+1,s => run n (tick s)

theorem add (n m : Nat) (s : State) : run (n+m) s = run m (run n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,run,run,ih]

def seek (w : Word) (i : Nat) : State := ⟨.seek,atHead w i,install (boot [])⟩

def copy (w : Word) (i : Nat) : State :=
  ⟨.copy,atHead w (i-1 : Int),install (boot (w.drop i))⟩

theorem seekRun (w : Word) (i : Nat) (h : i ≤ w.length) :
    run i (seek w 0) = seek w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [add i,ih (by omega)]
    simp [seek,run,tick,atHead,Physical.scan,show ¬(i : Int) < 0 by omega,List.getElem?_eq_getElem h]

theorem turn (w : Word) : run (w.length+1) (seek w 0) = copy w w.length := by
  rw [add w.length,seekRun _ _ (by omega)]
  simp [seek,copy,run,tick,atHead,Physical.scan]

theorem put (b : Bool) (v : Word) :
    let s := install (boot v)
    let t := s.tapes.field
    let r := replace s (Physical.move t ⟨Physical.scan t,.right⟩)
    replace r (Physical.move r.tapes.field ⟨some b,.stay⟩) = install (boot (b::v)) := by
  let t := Physical.place v
  let u := Physical.move t ⟨Physical.scan t,.right⟩
  change replace (replace (install (boot v)) u) (Physical.move u ⟨some b,.stay⟩) = _
  rw [show Physical.move u ⟨some b,.stay⟩ = Physical.place (b::v) from Physical.push b v]
  rfl

theorem backward (w : Word) (i : Nat) (h : i ≤ w.length) :
    run (2*i) (copy w i) = copy w 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,add]
    have a : run 2 (copy w (i+1)) = copy w i := by
      have e : ((i+1 : Nat) : Int)-1 = i := by omega
      simp only [copy,atHead,run,tick,e,Physical.scan,Int.natCast_nonneg,
        Int.not_lt.mpr,if_false,Int.toNat_natCast,List.getElem?_eq_getElem h]
      rw [List.drop_eq_getElem_cons h]
      exact congrArg (fun s => State.mk .copy (atHead w (i-1 : Int)) s) (put w[i] (w.drop (i+1)))
    rw [a,ih (by omega)]

end ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader
