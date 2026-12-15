import ATL.Complexity.RootChoice

/-! Ordered root output for any fixed number of complete address groups. -/
namespace ATL.Complexity.RootBatch
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream RootSuccessors

variable {n a H k c b : Nat} {w : Word}

abbrev Writer := Σ r : Nat, Transducer r 1

def extend (n a k : Nat) (M : Writer) (R : Routine) : Writer :=
  ⟨_,RootTarget.emit (M.2.chain (IndexMarker.program n a k).runOn) R⟩

def Appends (c k : Nat) (w : Word) (M N : Writer) (b : Nat) (field : Word) : Prop :=
  ∃ d, N.2.FirstHalt w d ∧ (N.2.run w d).input = (M.2.run w b).input ∧
    (N.2.run w d).head = offset c 4 w ∧ (N.2.run w d).tape = (M.2.run w b).tape ∧
    ClaimInit.Ready c k w (N.2.run w d).tape 0 0 ∧
    N.2.output w d = M.2.output w b ++ field ∧ N.2.space w d = M.2.space w b

theorem single (M : Writer) {R : Routine} {v : StateId n a (deadline k w.length)}
    (write : RootTarget.Writes k R v c w)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (first : M.2.FirstHalt w b) (head : (M.2.run w b).head = offset c 4 w)
    (ready : ClaimInit.Ready c k w (M.2.run w b).tape 0 0) :
    Appends c k w M (extend n a k M R) b (putIndex v []) := by
  obtain ⟨d,xs,h,len,val,cursor,home,tape,out,peak⟩ :=
    IndexMarker.chain_load first head ready cap
  obtain ⟨j,hj,pos,back,same,s,o,space⟩ := RootTarget.append write h home ready len val tape
  rw [out] at o
  exact ⟨j,hj,pos.trans cursor,back,same,s,o,space.trans peak⟩

abbrev Move (n a H : Nat) := Circular.Index H × Fin (3+a) × Fin n

def routine (D : Machine n a) (k : Nat) (m : Move n a H) :=
  RootChoice.choose D k m.1.val m.2.1 m.2.2

def field (D : Machine n a) (m : Move n a H) :=
  putIndex (destination D m.1 m.2.1 m.2.2) []

theorem sequence_run (D : Machine n a) (ms : List (Move n a (deadline k w.length)))
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (M : Writer) (first : M.2.FirstHalt w b) (head : (M.2.run w b).head = offset c 4 w)
    (ready : ClaimInit.Ready c k w (M.2.run w b).tape 0 0) :
    Appends c k w M ((ms.map (routine D k)).foldl (extend n a k) M) b
      (ms.flatMap (field D)) := by
  induction ms generalizing M b with
  | nil => exact ⟨b,first,rfl,head,rfl,ready,(List.append_nil _).symm,rfl⟩
  | cons m ms ih =>
    obtain ⟨j,h,pos,home,tape,s,out,peak⟩ := single M
      (RootChoice.writes D m.1 m.2.1 m.2.2 cap) cap first head ready
    obtain ⟨d,halt,cursor,back,same,done,o,space⟩ := ih _ h home s
    rw [out,List.append_assoc] at o
    exact ⟨d,halt,cursor.trans pos,back,same.trans tape,done,o,space.trans peak⟩

def moves (n a : Nat) (is : List (Circular.Index H)) : List (Move n a H) :=
  is.flatMap fun i => (List.finRange (3+a)).flatMap fun s =>
    (List.finRange n).map fun q => (i,s,q)

def schedule (D : Machine n a) (k count : Nat) : List Routine :=
  (List.range count).flatMap fun j => (List.finRange (3+a)).flatMap fun s =>
    (List.finRange n).map fun q => RootChoice.choose D k j s q

def initialMoves (n a H count : Nat) :=
  moves n a ((List.finRange (Circular.width H)).take count)

theorem schedule_eq (D : Machine n a) (k count : Nat) (le : count ≤ Circular.width H) :
    (initialMoves n a H count).map (routine D k) = schedule D k count := by
  have ids : (List.finRange (Circular.width H)).map Fin.val = List.range (Circular.width H) := by
    rw [List.range_eq_range']
    simpa using (ClaimRows.consecutive_map (m := Circular.width H) 0)
  have cut := congrArg (List.take count) ids
  rw [← List.map_take,List.take_range,Nat.min_eq_left le] at cut
  rw [schedule,← cut,List.flatMap_map]
  simp only [initialMoves,moves,List.map_flatMap,List.map_map,Function.comp_def,routine]

theorem fields_eq (D : Machine n a) (H count : Nat) :
    ∃ tail, bits D H = (initialMoves n a H count).flatMap (field D) ++ tail := by
  have full : bits D H =
      (moves n a (List.finRange (Circular.width H))).flatMap (field D) := by
    simp only [bits,moves,List.flatMap_assoc,List.flatMap_map,field]
  rw [full,moves,← List.take_append_drop count (List.finRange (Circular.width H)),
    List.flatMap_append,List.flatMap_append]
  exact ⟨_,rfl⟩

theorem length_fixed {α β : Type} (l : List α) (f : α → List β) (d : Nat)
    (h : ∀ x, (f x).length = d) : (l.flatMap f).length = l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem fields_length (D : Machine n a) (count : Nat) (le : count ≤ Circular.width H) :
    ((initialMoves n a H count).flatMap (field D)).length =
      count * ((3+a)*n) * indexWidth (stateCount n a H) := by
  rw [length_fixed _ (field D) (indexWidth (stateCount n a H)) (fun m => field_length D m.1 m.2.1 m.2.2)]
  unfold initialMoves moves
  rw [length_fixed _ _ ((3+a)*n),List.length_take,List.length_finRange,Nat.min_eq_left le]
  intro i
  rw [length_fixed _ _ n,List.length_finRange]
  intro s
  rw [List.length_map,List.length_finRange]

theorem exact_prefix (D : Machine n a) (k : Nat) (w : Word) (count : Nat)
    (le : count ≤ Circular.width (deadline k w.length)) :
    let H := deadline k w.length
    let word := streamedWord D k w
    word.take (RootTarget.start n a H + count * ((3+a)*n) * indexWidth (stateCount n a H)) =
      word.take (RootTarget.start n a H) ++ (initialMoves n a H count).flatMap (field D) := by
  intro H word
  obtain ⟨tail,eq⟩ := RootRow.split_stream D k w
  obtain ⟨rest,h⟩ := fields_eq D H count
  rw [← RootRow.prefix_eq,← bits_eq,h,← List.append_assoc,List.append_assoc _ rest] at eq
  rw [← fields_length D count le]
  cases e : (initialMoves n a H count).flatMap (field D) with
  | nil => simp
  | cons x l =>
    rw [e] at eq
    exact RootTarget.prefix_of_split eq (by simp)

def machine (D : Machine n a) (c k count : Nat) : Writer :=
  (schedule D k count).foldl (extend n a k) ⟨_,RootRow.machine n a c k⟩

/-- Count is fixed before input. A complete row at a given width does not
supply one finite controller for all widths. -/
theorem ordered_prefix (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ (count : Nat) (w : Word), count ≤ Circular.width (deadline k w.length) →
      let I := ClaimInit.machine c k
      let N := (machine D c k count).2
      let H := deadline k w.length
      ceiling n a H < 2^widthAt c w ∧
      ∃ v d, I.FirstHalt w v ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take
          (RootTarget.start n a H + count * ((3+a)*n) * indexWidth (stateCount n a H)) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 4 w ∧
        (N.run w d).tape = (I.run w v).tape ∧
        ClaimInit.Ready c k w (N.run w d).tape 0 0 ∧
        N.space w d = I.space w v ∧
        N.space w d ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := RootRow.before_successors D k
  refine ⟨c,fun count w le => ?_⟩
  obtain ⟨cap,v,b,hv,hb,out,pos,head,tape,ready,space,bound⟩ := all w
  have batch := sequence_run D (initialMoves n a (deadline k w.length) count) cap
    ⟨_,RootRow.machine n a c k⟩ hb head ready
  rw [schedule_eq D k count le] at batch
  obtain ⟨d,h,cursor,home,same,s,o,peak⟩ := batch
  change _ = (RootRow.machine n a c k).output w b ++ _ at o
  rw [out] at o
  exact ⟨cap,v,d,hv,h,o.trans (exact_prefix D k w count le).symm,cursor.trans pos,home,
    same.trans tape,s,peak.trans space,Nat.le_trans (Nat.le_of_eq peak) bound⟩

/-- Eight groups are available uniformly, including the empty input at k = 0. -/
theorem eight_groups (k : Nat) (w : Word) : 8 ≤ Circular.width (deadline k w.length) := by
  have h := (Circular.bits_spec w.length ((w.length+2)^k)).1
  unfold Circular.width deadline
  omega

end ATL.Complexity.RootBatch
