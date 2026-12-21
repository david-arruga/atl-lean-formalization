import ATL.Encoding.RelationTapes
import ATL.Encoding.ListedProjectReader

namespace ATL.Encoding.Listed.Relation.Reader.Serial.Loader
open Forward.Stack Forward.Physical
open Wire.Pull.Project.Model.Reader (atHead)

inductive Stage (K : Nat) where
  | fuel (n : Fin (K+1))
  | mark (n : Fin (K+1))
  | seek | copy | write (b : Bool) | active

structure Machine (K : Nat) where
  stage : Stage K
  input : Tape
  body : Tapes.System

variable {K : Nat}

def stopped (x : Machine K) : Bool :=
  match x.stage with
  | .active => Tapes.stopped x.body.phase
  | _ => false

def tick (x : Machine K) : Machine K :=
  let c := x.input
  let s := x.body
  let f := s.tapes.usedAction
  let t := s.tapes.menu
  match x.stage with
  | .fuel i => match i with
    | ⟨0,_⟩ => ⟨.seek,c,s⟩
    | ⟨n+1,h⟩ => ⟨.mark ⟨n,by omega⟩,c,
        {s with tapes := {s.tapes with usedAction := move f ⟨Forward.Physical.scan f,.right⟩}}⟩
  | .mark i => ⟨.fuel i,c,{s with tapes := {s.tapes with usedAction := move f ⟨some true,.stay⟩}}⟩
  | .seek => match Forward.Physical.scan c with
    | some _ => ⟨.seek,{c with head := c.head+1},s⟩
    | none => ⟨.copy,{c with head := c.head-1},s⟩
  | .copy => match Forward.Physical.scan c with
    | some b => ⟨.write b,{c with head := c.head-1},
        {s with tapes := {s.tapes with menu := move t ⟨Forward.Physical.scan t,.right⟩}}⟩
    | none => ⟨.active,c,s⟩
  | .write b => ⟨.copy,c,{s with tapes := {s.tapes with menu := move t ⟨some b,.stay⟩}}⟩
  | .active => ⟨.active,c,Tapes.pulse s⟩

def run : Nat → Machine K → Machine K
  | 0,x => x
  | n+1,x => run n (tick x)

theorem add (n m : Nat) (s : Machine K) : run (n+m) s = run m (run n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,run,run,ih]

def seed (w : Word) (i : Fin (K+1)) (n : Nat) : Machine K :=
  ⟨.fuel i,atHead w 0,Tapes.install (start n [])⟩

def boot (K : Nat) (w : Word) : Machine K := seed w ⟨K,by omega⟩ 0

def seek (K : Nat) (w : Word) (i : Nat) : Machine K :=
  ⟨.seek,atHead w i,Tapes.install (start K [])⟩

def copy (K : Nat) (w : Word) (i : Nat) : Machine K :=
  ⟨.copy,atHead w (i-1 : Int),Tapes.install (start K (w.drop i))⟩

def active (K : Nat) (w : Word) (s : Tapes.System) : Machine K :=
  ⟨.active,atHead w (-1),s⟩

theorem mark (w : Word) (i n : Nat) (h : i+1 < K+1) :
    run 2 (seed w (K := K) ⟨i+1,h⟩ n) = seed w ⟨i,by omega⟩ (n+1) := by
  let t := place (bars n)
  let u := move t ⟨Forward.Physical.scan t,.right⟩
  let s := Tapes.install (start n [])
  have a : move u ⟨some true,.stay⟩ = place (bars (n+1)) := push true _
  exact congrArg (fun v => Machine.mk (K := K) (.fuel ⟨i,by omega⟩) (atHead w 0)
    {s with tapes := {s.tapes with usedAction := v}}) a

theorem load (w : Word) (i n : Nat) (e : n+i = K) :
    run (2*i+1) (seed w (K := K) ⟨i,by omega⟩ n) = seek K w 0 := by
  induction i generalizing n with
  | zero =>
    rw [Nat.add_zero] at e
    subst n
    rfl
  | succ i ih =>
    rw [show 2*i.succ+1 = 2+(2*i+1) by omega,add,mark]
    exact ih _ (by omega)

theorem forward (K : Nat) (w : Word) (i : Nat) (h : i ≤ w.length) :
    run i (seek K w 0) = seek K w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [add i,ih (by omega)]
    simp [seek,run,tick,atHead,Forward.Physical.scan,show ¬(i : Int) < 0 by omega,List.getElem?_eq_getElem h]

theorem turn (K : Nat) (w : Word) :
    run (w.length+1) (seek K w 0) = copy K w w.length := by
  rw [add w.length,forward _ _ _ (by omega)]
  simp [seek,copy,run,tick,atHead,Forward.Physical.scan]

theorem put (K : Nat) (b : Bool) (v : Word) :
    let s := Tapes.install (start K v)
    let t := s.tapes.menu
    let u := move t ⟨Forward.Physical.scan t,.right⟩
    {s with tapes := {s.tapes with menu := move u ⟨some b,.stay⟩}} =
      Tapes.install (start K (b::v)) := by
  exact congrArg (fun t =>
    let s := Tapes.install (start K v)
    {s with tapes := {s.tapes with menu := t}}) (push b v)

theorem backward (K : Nat) (w : Word) (i : Nat) (h : i ≤ w.length) :
    run (2*i) (copy K w i) = copy K w 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,add]
    have a : run 2 (copy K w (i+1)) = copy K w i := by
      have e : ((i+1 : Nat) : Int)-1 = i := by omega
      simp only [copy,atHead,run,tick,e,Forward.Physical.scan,Int.natCast_nonneg,
        Int.not_lt.mpr,if_false,Int.toNat_natCast,List.getElem?_eq_getElem h]
      rw [List.drop_eq_getElem_cons h]
      exact congrArg (fun s => Machine.mk .copy (atHead w (i-1 : Int)) s) (put K w[i] (w.drop (i+1)))
    rw [a,ih (by omega)]

def setup (K B : Nat) := 2*K+3*B+3

theorem ready (K : Nat) (w : Word) :
    run (setup K w.length) (boot K w) = active K w (Tapes.install (start K w)) := by
  rw [show setup K w.length = (2*K+1)+((w.length+1)+(2*w.length+1)) by unfold setup; omega,
    boot,add,load w K 0 (by omega),add,turn,add (2*w.length),backward _ _ _ (by omega)]
  simp [copy,active,run,tick,Forward.Physical.scan,atHead]

end ATL.Encoding.Listed.Relation.Reader.Serial.Loader
