import ATL.Encoding.ListedDirectoryFrame

namespace ATL.Encoding.Listed.Wire.Pull.Directory

variable {k p q : Nat}

theorem menu_failure (k q : Nat) (u : Word)
    (bad : (directory (choices q) k u).out.1 = none) :
    (directory (choices q) k u).slots = 0 := by
  let t := seqT (many (choices q) k u) fun xs r =>
    if h : xs.length = k then pureT (Field.pack xs h) r else failT
  have z : Sound 0 u (((menu q).directory k).run u) t := by
    unfold t Field.directory
    apply join (many_ok (choices_ok q) _ _)
    intro xs r
    split
    · exact done ..
    · exact failed
  change t.out.1 = none at bad
  change t.slots + (if t.out.1.isSome then k else 0) = 0
  have := z.space
  simp [bad]
  omega

theorem row_failure (k p q : Nat) (hp : 0 < p) (u : Word)
    (bad : (line k p q u).out.1 = none) : (line k p q u).slots = 0 := by
  have z : (Pull.labels p u).slots = 0 := by
    simpa using (labels_ok p hp u).space
  unfold line at bad ⊢
  cases h : (Pull.labels p u).out.1 with
  | none => simp [seqT,h,z]
  | some v =>
    obtain ⟨l,r⟩ := v
    cases t : (directory (choices q) k r).out.1 with
    | none => simp [seqT,h,t,z,menu_failure _ _ _ t]
    | some a => cases a; simp [seqT,h,t,pureT,ScanCost.success] at bad

theorem failed_tail (hp : 0 < p) (xs : List (Row k p q)) (u : Word)
    (bad : (line k p q u).out.1 = none) :
    let t := many (line k p q) (xs.length+1) (xs.flatMap (row k p q hp).bits ++ u)
    t.out.1 = none ∧ t.slots = xs.length*k := by
  induction xs with
  | nil => simp [many,seqT,bad,row_failure _ _ _ hp _ bad]
  | cons a xs ih =>
    let v := xs.flatMap (row k p q hp).bits ++ u
    have e : (line k p q ((row k p q hp).bits a ++ v)).out.1 = some (a,v) := by
      rw [(line_ok k p q hp _).erase]
      exact Field.roundTrip ..
    have cost := pays_line k p q hp _ _ _ e
    dsimp only [v] at e cost
    obtain ⟨no,eq⟩ := ih
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,many]
    simp only [seqT,e,cost,no,eq,Nat.succ_mul]
    exact ⟨trivial,Nat.add_comm ..⟩

theorem failed_last (hp : 0 < p) (xs : List (Row k p q)) (u : Word)
    (bad : (line k p q u).out.1 = none) :
    let t := directory (line k p q) (xs.length+1) (xs.flatMap (row k p q hp).bits ++ u)
    t.out.1 = none ∧ t.slots = xs.length*k := by
  obtain ⟨no,eq⟩ := failed_tail hp xs u bad
  simp [directory,seqT,no,eq]

def broken (K P Q : Block.Positive) (s : Fin Q.val)
    (xs : List (Row K.val P.val Q.val)) (u : Word) :=
  Field.positive.bits K ++ (Field.positive.bits P ++ (Field.positive.bits Q ++
    ((Field.dest Q.val).bits s ++ (xs.flatMap (row K.val P.val Q.val P.property).bits ++ u))))

theorem broken_frame (K P Q : Block.Positive) (s : Fin Q.val)
    (xs : List (Row K.val P.val Q.val)) (u : Word) (len : xs.length+1 = Q.val)
    (bad : (line K.val P.val Q.val u).out.1 = none) :
    let t := front (broken K P Q s xs u)
    t.out.1 = none ∧ t.slots = xs.length*K.val := by
  obtain ⟨no,eq⟩ := failed_last P.property xs u bad
  rw [len] at no eq
  have pos (x : Block.Positive) (r : Word) :
      (positive (Field.positive.bits x ++ r)).out.1 = some (x,r) := by
    rw [(positive_ok _).erase]
    exact Field.roundTrip ..
  have start (r : Word) :
      (dest Q.val ((Field.dest Q.val).bits s ++ r)).out.1 = some (s,r) := by
    rw [(dest_ok ..).erase]
    exact Field.roundTrip ..
  simp only [front,broken,seqT,pos,start,no,eq]
  simp [positive,dest,fixed]

theorem broken_compiler (K P Q : Block.Positive) (s : Fin Q.val)
    (xs : List (Row K.val P.val Q.val)) (u : Word) (len : xs.length+1 = Q.val)
    (bad : (line K.val P.val Q.val u).out.1 = none) :
    let r := (executeFlat (broken K P Q s xs u)).1.report
    r.result = .malformed ∧ r.slots = xs.length*K.val := by
  obtain ⟨no,eq⟩ := broken_frame K P Q s xs u len bad
  simp only [execute_eq,Header.receipt_eq,Local.erase,compile,no,eq]
  trivial

end ATL.Encoding.Listed.Wire.Pull.Directory
