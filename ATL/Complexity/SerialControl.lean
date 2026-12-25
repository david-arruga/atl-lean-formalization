import ATL.Complexity.SerialProgram

/-! Continuations for a scan. The list of live controls depends on the
syntax only. A loop reuses its body and does not grow the continuation. -/
namespace ATL.Complexity.Serial
open Transducer Encoding

inductive Frame where
  | choose (x y : Prog)
  | again (p : Prog)
  deriving DecidableEq

inductive PC where
  | boot (p : Prog)
  | exec (p : Prog) (k : List Frame)
  | ret (b : Bool) (k : List Frame)
  deriving DecidableEq

def nodes : Prog → List Frame → List PC
  | .branch p x y, k =>
    .exec (.branch p x y) k :: .ret true k :: .ret false k ::
    (nodes p (.choose x y :: k) ++ nodes x k ++ if x = y then [] else nodes y k)
  | .loop p, k =>
    .exec (.loop p) k :: .ret true k :: .ret false k :: nodes p (.again p :: k)
  | p, k => [.exec p k, .ret true k, .ret false k]

def final : PC → Bool
  | .ret _ [] => true
  | _ => false

structure Order where
  pc : PC
  im : Motion := .stay
  act : Action

def direct (q : PC) (c : Ink) (m : Motion := .stay) : Order :=
  {pc := q, im := m, act := {write := c}}

def digit : InputSymbol → Option Bool
  | .bit b => some b
  | _ => none

def issue (q : PC) (i : InputSymbol) (c : Ink) : Order :=
  match q with
  | .boot p => direct (.exec p []) c .right
  | .exec (.atom r) k =>
    let a := r (digit i) c
    ⟨.ret a.flag k, if a.take then .right else .stay, a⟩
  | .exec .reset k => match i with
    | .left => direct (.ret true k) c .right
    | _ => direct q c .left
  | .exec (.branch p x y) k => direct (.exec p (.choose x y :: k)) c
  | .exec (.loop p) k => direct (.exec p (.again p :: k)) c
  | .ret b (.choose x y :: k) => direct (.exec (if b then x else y) k) c
  | .ret true (.again p :: k) => direct (.exec (.loop p) k) c
  | .ret false (.again _ :: k) => direct (.ret false k) c
  | .ret _ [] => direct q c

structure Site (w : Word) where
  pc : PC
  pos : Position w
  j : Nat
  tape : Nat → Ink

variable {w : Word} {B : Nat} {L K : List PC} {x y z : Site w} {u v : Word}

def step (x : Site w) (a : Order) : Site w :=
  ⟨a.pc,shift x.pos a.im,move x.j a.act.move,put x.tape x.j a.act.write⟩

inductive Trace (L : List PC) (B : Nat) : Site w → Site w → Word → Prop where
  | one {x : Site w} {a : Order} (live : final x.pc = false) (mem : x.pc ∈ L)
      (inst : issue x.pc (read w x.pos) (x.tape x.j) = a) (room : (step x a).j ≤ B) :
      Trace L B x (step x a) a.act.emit.toList
  | join {x y z : Site w} {u v : Word} (h : Trace L B x y u) (g : Trace L B y z v) : Trace L B x z (u ++ v)

theorem Trace.lift (h : Trace L B x y v) (sub : L ⊆ K) : Trace K B x y v := by
  induction h with
  | one l m e b => exact .one l (sub m) e b
  | join _ _ a b => exact .join a b

theorem jump {q r : PC} {i : Position w} {j : Nat} {t : Nat → Ink}
    (m : q ∈ L) (live : final q = false)
    (e : issue q (read w i) (t j) = direct r (t j)) (a : j ≤ B) :
    Trace L B ⟨q,i,j,t⟩ ⟨r,i,j,t⟩ [] := by
  have g := Trace.one (L := L) (B := B) (x := (⟨q,i,j,t⟩ : Site w)) live m e a
  simpa [step,direct,move,shift] using g

def Here (w r : Word) (i : Position w) := 0 < i.val ∧ w.drop (i.val-1) = r

def first (w : Word) : Position w := ⟨1,by omega⟩

theorem first_here (w : Word) : Here w w (first w) := by exact ⟨Nat.zero_lt_succ _,rfl⟩

theorem here_digit {r : Word} {i : Position w} (h : Here w r i) :
    digit (read w i) = r.head? := by
  obtain ⟨a,rfl⟩ := h
  simp only [Transducer.read,if_neg (Nat.ne_of_gt a),List.head?_drop]
  cases w[i.val-1]? <;> rfl

theorem here_next {r : Word} {i : Position w} (h : Here w r i) (b : Bool) :
    Here w (if b then r.tail else r) (shift i (if b then .right else .stay)) := by
  cases b
  · exact h
  obtain ⟨a,rfl⟩ := h
  simp only [if_true,shift,Here,List.tail_drop]
  constructor
  · omega
  by_cases e : i.val ≤ w.length
  · congr 1; omega
  rw [List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by omega)]

theorem rewind {k : List Frame} {t : Nat → Ink} {j : Nat} (a : j ≤ B)
    (m : PC.exec .reset k ∈ L) (i : Position w) :
    Trace L B ⟨.exec .reset k,i,j,t⟩ ⟨.ret true k,first w,j,t⟩ [] := by
  obtain ⟨n,h⟩ := i
  induction n with
  | zero =>
    have e : issue (.exec .reset k) (read w 0) (t j) = direct (.ret true k) (t j) .right := rfl
    have g := Trace.one (L := L) (B := B)
      (x := (⟨.exec .reset k,0,j,t⟩ : Site w)) rfl m e a
    have sh : shift (0 : Position w) .right = first w := by
      apply Fin.ext; simp [shift,first]
    simpa [step,direct,move,sh] using g
  | succ n ih =>
    let i : Position w := ⟨n+1,h⟩
    have e : issue (.exec .reset k) (read w i) (t j) =
        direct (.exec .reset k) (t j) .left := by
      simp only [Transducer.read,i,Nat.add_one_ne_zero,if_false]
      cases w[n+1-1]? <;> rfl
    have g := Trace.one (L := L) (B := B)
      (x := (⟨.exec .reset k,i,j,t⟩ : Site w)) rfl m e a
    have g' : Trace L B ⟨.exec .reset k,i,j,t⟩ ⟨.exec .reset k,⟨n,by omega⟩,j,t⟩ [] := by
      simpa [step,direct,move,shift,i] using g
    exact .join g' (ih (by omega))

end ATL.Complexity.Serial
