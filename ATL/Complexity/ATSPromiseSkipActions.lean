import ATL.Complexity.ATSPromiseSkipPaths

/-! Address payloads, then complete proposals. The action loop
may stop after any given number of proposals. -/
namespace ATL.Complexity.ATSPromise.Skip
open Encoding Listed ATSStack ATSPrintIndex
set_option maxHeartbeats 800000
variable {q : Nat}

theorem destinations (s : Q) (xs : List (Fin q)) (w : Word) (r p k a b : Nat) :
    (scanner s).Path (pos .dest (Proposal.block xs ++ w) r p k a xs.length (indexWidth q) 0 b)
      (5*(Proposal.block xs).length+1) (pos .actions w r p k a 0 (indexWidth q) 0 b) := by
  induction xs with
  | nil => exact .step rfl
  | cons i xs ih =>
    let u := (Field.dest q).bits i
    let v := Proposal.block xs ++ w
    have l : u.length = indexWidth q := by simp [u,Field.dest,Block.index,putIndex_length]
    have e : Proposal.block (i::xs) = u ++ Proposal.block xs := List.flatMap_cons
    have h : (scanner s).Path (pos .dest (u ++ v) r p k a (xs.length+1) (indexWidth q) 0 b)
        1 (pos .bits (u ++ v) r p k a xs.length (indexWidth q) 0 b) :=
      .step (congrArg (State.mk Q.bits) (by funext j; cases j <;> rfl))
    have f := bits s u v r p k a xs.length 0 b
    rw [l,Nat.zero_add] at f
    have g := back s v r p k a xs.length 0 (indexWidth q) b
    rw [Nat.zero_add] at g
    rw [e,List.append_assoc,List.length_cons]
    exact (((h.trans f).trans g).trans ih).mono (by
      rw [List.length_append,l]
      have := indexWidth_pos q
      omega)

def proposals (xs : List (List (Fin q))) := xs.flatMap (Field.dest q).list.bits

theorem form {A : Type} (f : Field A) (xs : List A) (w : Word) :
    f.list.bits xs ++ w = putHeader xs.length (xs.flatMap f.bits ++ w) := by
  simp only [Field.list,Field.count,← putHeader_append,List.nil_append]

theorem length {A : Type} (f : Field A) (xs : List A) :
    (f.list.bits xs).length = xs.length + 1 + (xs.flatMap f.bits).length := by
  simp [Field.list,Field.count,putHeader_length] <;> omega

theorem actions (s : Q) (xs : List (List (Fin q))) (w : Word) (r p k b : Nat) :
    (scanner s).Path (pos .actions (proposals xs ++ w) r p k xs.length 0 (indexWidth q) 0 b)
      (5*(proposals xs).length+1) (pos .menus w r p k 0 0 (indexWidth q) 0 b) := by
  induction xs with
  | nil => exact .step rfl
  | cons x xs ih =>
    let v := proposals xs ++ w
    let u := Proposal.block x ++ v
    have e : proposals (x::xs) = (Field.dest q).list.bits x ++ proposals xs := List.flatMap_cons
    have h : (scanner s).Path
        (pos .actions (putHeader x.length u) r p k (xs.length+1) 0 (indexWidth q) 0 b)
        1 (pos .size (putHeader x.length u) r p k xs.length 0 (indexWidth q) 0 b) :=
      .step (congrArg (State.mk Q.size) (by funext j; cases j <;> rfl))
    have f := size s u r p k xs.length 0 (indexWidth q) 0 b x.length
    rw [Nat.zero_add] at f
    rw [e,List.append_assoc,form,List.length_cons]
    exact (((h.trans f).trans (destinations s x v r p k xs.length b)).trans ih).mono (by
      rw [List.length_append,length]
      unfold Proposal.block
      omega)

end ATL.Complexity.ATSPromise.Skip
