import ATL.Encoding.ListedLocalCompiler

namespace ATL.Encoding.Listed.Wire.Pull.Local
open ScanCost


variable {q : Nat}

def block (xs : List (Fin q)) (u : Word) := xs.flatMap (Field.dest q).bits ++ u

theorem leading (a : Fin q) (xs : List (Fin q)) (u : Word) :
    (idx q (block (a :: xs) u)).trace.out.1 = some (a,block xs u) ∧
    (idx q (block (a :: xs) u)).work =
      { copies := indexWidth q, indexCells := indexWidth q } := by
  rw [block,List.flatMap_cons,List.append_assoc]
  constructor
  · rw [(idx_ok ..).erase,(dest_ok ..).erase]; exact Field.roundTrip ..
  · have le : indexWidth q ≤ ((Field.dest q).bits a ++ (xs.flatMap (Field.dest q).bits ++ u)).length := by
      simp [Field.dest,Block.index,putIndex_length]
    simp only [idx,fixedJ,prefixWork,cut_spec,if_pos le,Option.isSome_some,if_true]
    rfl

theorem late_failure (xs : List (Fin q)) (u : Word) (bad : readIndex q u = none) :
    let j := collect false (idx q) (xs.length+1) (block xs u)
    let m := xs.length * indexWidth q + if indexWidth q ≤ u.length then indexWidth q else 0
    j.trace.out.1 = none ∧ j.work = { copies := m, indexCells := m, staged := xs.length } := by
  have no : (idx q u).trace.out.1 = none := by
    rw [(idx_ok ..).erase,(dest_ok ..).erase]
    exact bad
  induction xs with
  | nil =>
    change (collect false (idx q) 1 u).trace.out.1 = none ∧ _
    simp only [block,List.flatMap_nil,List.nil_append,List.length_nil,collect,charge,bindJ,no,
      Option.isSome_none,Bool.false_eq_true,if_false,Nat.zero_mul,Nat.zero_add]
    simp [idx,fixedJ,prefixWork,cut_spec]
  | cons a xs ih =>
    obtain ⟨eq,cost⟩ := leading a xs u
    obtain ⟨none',work⟩ := ih
    rw [List.length_cons,collect]
    simp only [charge,bindJ,eq,none',work,cost,Option.isSome_some,Option.isSome_none,
      Bool.false_eq_true,if_false,if_true,add,Work.mk.injEq,Nat.succ_mul]
    constructor
    · trivial
    · repeat' first | constructor | omega

theorem successful (xs : List (Fin q)) (u : Word) :
    let j := collect false (idx q) xs.length (block xs u)
    let m := xs.length * indexWidth q
    j.trace.out.1 = some (xs,u) ∧
      j.work = { copies := m, indexCells := m, staged := xs.length, conses := xs.length } := by
  induction xs with
  | nil => simp [block,collect,free,pureT,success]
  | cons a xs ih =>
    obtain ⟨eq,cost⟩ := leading a xs u
    obtain ⟨yes,work⟩ := ih
    rw [List.length_cons,collect]
    simp only [charge,bindJ,eq,yes,work,cost,Option.isSome_some,if_true,free,pureT,
      success,add,Work.mk.injEq,Nat.succ_mul]
    constructor
    · trivial
    · repeat' first | constructor | omega

end ATL.Encoding.Listed.Wire.Pull.Local
