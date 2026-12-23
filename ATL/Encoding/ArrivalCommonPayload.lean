import ATL.Encoding.ArrivalCommonControl

/-! Exact stack clocks for a fixed-width destination and a unary list of
destinations. Empty proposals, duplicate destinations and a nonempty
following input use the same transitions. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
open Physical Stack
variable {u : Nat}

theorem reset (j : Job) (d : Frame) (s : Word) (l : Log) (a t n : Nat) :
    run (n+1) (state (.reset j) d s l a t n) =
      state (.targets j) {d with width := d.width+n} s l a t := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [run,show d.width + (n+1) = d.width+1+n by omega]
    exact ih {d with width := d.width+1}

theorem bits (j : Job) (d : Frame) (x s : Word) (l : Log) (a t n : Nat) :
    run (x.length+1)
        (state (.bits j) {d with width := x.length} (x ++ s) l a t n) =
      state (.reset j) {d with width := 0} s (l.write j.search j.copy x)
        a t (n+x.length) := by
  induction x generalizing n l with
  | nil => rw [write_nil]; rfl
  | cons b x ih =>
    rw [List.length_cons,run,show n + (x.length+1) = n+1+x.length by omega]
    have h := ih (l.write j.search j.copy [b]) (n+1)
    rw [write_append] at h
    cases j with
    | mk r f => cases r <;> cases f <;> exact h

theorem destination (j : Job) (d : Frame) (x s : Word) (l : Log) (a t : Nat)
    (h : x.length = d.width) :
    run (1 + (d.width+1) + (d.width+1))
        (state (.targets j) d (x ++ s) l a (t+1)) =
      state (.targets j) d s (l.write j.search j.copy x) a t := by
  have g := bits j d x s l a t 0
  rw [h,Nat.zero_add] at g
  rw [add,add 1,show run 1 (state (.targets j) d (x ++ s) l a (t+1)) =
      state (.bits j) d (x ++ s) l a t by rfl,g,reset]
  simp

def payload (xs : List (Fin u)) := xs.flatMap (Field.dest u).bits

theorem targets (j : Job) (d : Frame) (xs : List (Fin u)) (s : Word)
    (l : Log) (a : Nat) (h : d.width = indexWidth u) :
    run (xs.length * (2*d.width+3) + 1)
        (state (.targets j) d (payload xs ++ s) l a xs.length) =
      state (.proposals j) d s (l.write j.search j.copy (payload xs)) a 0 := by
  induction xs generalizing l with
  | nil => simp only [payload,List.flatMap_nil,write_nil,List.length_nil,Nat.zero_mul]; rfl
  | cons x xs ih =>
    let w := (Field.dest u).bits x
    have e : w.length = d.width := by simp [w,h,Field.dest,Block.index,putIndex_length]
    rw [show payload (x::xs) = w ++ payload xs by rfl,List.append_assoc,List.length_cons,
      Nat.succ_mul,show xs.length * (2*d.width+3) + (2*d.width+3) + 1 =
        1+(d.width+1)+(d.width+1)+(xs.length*(2*d.width+3)+1) by omega,
      add,destination _ _ _ _ _ _ _ e,ih,write_append]

theorem inner (j : Job) (d : Frame) (s : Word) (l : Log) (a n m : Nat) :
    run (n+1) (state (.inner j) d (putHeader n s) l a m) =
      state (.targets j) d s (l.write j.search j.copy (putHeader n [])) a (m+n) := by
  induction n generalizing l m with
  | zero =>
    cases j with
    | mk r f => cases r <;> cases f <;> rfl
  | succ n ih =>
    rw [run,show m+(n+1) = m+1+n by omega]
    have g := ih (l.write j.search j.copy [true]) (m+1)
    rw [write_append] at g
    cases j with
    | mk r f => cases r <;> cases f <;> exact g

def proposal (xs : List (Fin u)) := (Field.dest u).list.bits xs

def proposalCost (w n : Nat) := 1 + (n+1) + (n*(2*w+3)+1)

theorem oneProposal (j : Job) (d : Frame) (xs : List (Fin u)) (s : Word)
    (l : Log) (a : Nat) (h : d.width = indexWidth u) :
    run (proposalCost d.width xs.length)
        (state (.proposals j) d (proposal xs ++ s) l (a+1) 0) =
      state (.proposals j) d s (l.write j.search j.copy (proposal xs)) a 0 := by
  rw [show proposal xs = putHeader xs.length [] ++ payload xs by rfl,
    List.append_assoc,← putHeader_append, List.nil_append,proposalCost,add,add 1,
    show run 1 (state (.proposals j) d (putHeader xs.length (payload xs ++ s)) l (a+1) 0) =
      state (.inner j) d (putHeader xs.length (payload xs ++ s)) l a 0 by rfl,
    inner,Nat.zero_add,targets _ _ _ _ _ _ h,write_append]

end ATL.Encoding.Listed.Forward.Common.Scanner
