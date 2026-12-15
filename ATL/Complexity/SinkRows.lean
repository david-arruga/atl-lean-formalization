import ATL.Complexity.RootComplete

/-! Emit the two absorbing rows in state order and expose the remaining table. -/
namespace ATL.Complexity.SinkRows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {n a H k c r b : Nat} {w : Word} {t : Tape} {M : Transducer r 1}

def idOf (n a H : Nat) (win : Bool) :=
  (states n a H).encode (if win then .win else .lose)

def header (win : Bool) : Word := [win,true,false,true,false]

def row (n a H : Nat) (win : Bool) :=
  header win ++ putIndex (idOf n a H win) []

theorem number (win : Bool) : (idOf n a H win).val = (if win then 1 else 2) := by
  cases win <;> rfl

theorem canonical (D : Machine n a) (G : Board n a H) (win : Bool) :
    ((input D G).rows (idOf n a H win)).bits = row n a H win := by
  rw [row_fields,idOf,(states n a H).decode_encode]
  cases win
  · change header false ++ (putIndex (idOf n a H false) [] ++ []) = _
    rw [List.append_nil]; rfl
  · change header true ++ (putIndex (idOf n a H true) [] ++ []) = _
    rw [List.append_nil]; rfl

theorem row_length (win : Bool) :
    (row n a H win).length = 5 + indexWidth (stateCount n a H) := by
  rw [row,List.length_append,putIndex_length]
  rfl

def cut (n a H : Nat) := RootTarget.start n a H +
  rootCount n a H * indexWidth (stateCount n a H)

def endCut (n a H : Nat) := cut n a H + 2 * (5 + indexWidth (stateCount n a H))

def remaining (D : Machine n a) (G : Board n a H) :=
  (ClaimRows.indices n a H ++ ChallengeRows.indices n a H).flatMap
    (fun j => ((input D G).rows j).bits) ++ payload

theorem split_stream (D : Machine n a) (k : Nat) (w : Word) :
    let H := deadline k w.length
    let word := streamedWord D k w
    word = word.take (cut n a H) ++ row n a H true ++ row n a H false ++
      remaining D (D.circle H w) := by
  intro H word
  let G := D.circle H w
  let Q := stateCount n a H
  let pre := FixedOutput.headers ++ putHeader Q [] ++ putIndex ((states n a H).encode .root) []
  let front := pre ++ RootRow.fields n a H ++ RootSuccessors.bits D H
  have len : front.length = cut n a H := by
    unfold front pre
    rw [List.length_append,List.length_append,List.length_append,List.length_append,
      putHeader_length,putIndex_length,RootRow.fields_length,RootSuccessors.bits_length]
    rfl
  have eq : word = pre ++ ((rowBlock 2 1 Q).seq Q).bits (input D G).rows ++ payload := by
    unfold word
    rw [FixedOutput.split_stream,FixedOutput.middle,← List.append_assoc,← List.append_assoc]
    rfl
  have table := Block.seq_bits (rowBlock 2 1 Q) Q (input D G).rows
  rw [← ChallengeRows.all_indices n a H,List.append_assoc] at table
  simp only [ChallengeRows.initial,List.cons_append,List.nil_append,List.flatMap_cons] at table
  have full : word = front ++ row n a H true ++ row n a H false ++ remaining D G := by
    rw [eq,table,← canonical D G true,← canonical D G false]
    unfold front
    rw [RootSuccessors.bits_eq D G]
    simp only [remaining,List.append_assoc]
    rw [← List.append_assoc (RootRow.fields n a H),← RootRow.row_split D G]
    rfl
  have take := congrArg (List.take front.length) full
  rw [List.append_assoc front,List.append_assoc front,List.take_append_of_le_length
    (Nat.le_refl _),List.take_length,len] at take
  rw [take]
  exact full

theorem exact_prefix (D : Machine n a) (k : Nat) (w : Word) :
    let H := deadline k w.length
    let word := streamedWord D k w
    let pre := word.take (cut n a H) ++ row n a H true ++ row n a H false
    word.take (endCut n a H) = pre ∧ pre.length = endCut n a H ∧
      word.drop (endCut n a H) = remaining D (D.circle H w) := by
  intro H word pre
  have full : word = pre ++ remaining D (D.circle H w) := split_stream D k w
  have len : pre.length = endCut n a H := by
    have root : (word.take (cut n a H)).length = cut n a H :=
      (RootComplete.prefix_lengths D k w).2.1
    unfold pre
    rw [List.length_append,List.length_append,root,row_length,row_length,endCut,Nat.two_mul]
    omega
  refine ⟨?_,len,?_⟩
  · rw [← len,full,List.take_left]
  · rw [← len,full,List.drop_left]

def writeIndex (n a k : Nat) (win : Bool) :=
  (Control.branch (IndexMarker.program n a k) (fun _ =>
    Control.branch (RootTarget.add k (if win then 1 else 2)) (fun _ => scanner))).farther

theorem index_at {j : Nat} (win : Bool) (bank : Bank c k w t j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (writeIndex n a k win) t t true
      (putIndex (idOf n a (deadline k w.length) win) []) := by
  obtain ⟨xs,len,val,one⟩ := IndexMarker.load 0 bank.ready cap
  let v := idOf n a (deadline k w.length) win
  have fit := IndexMarker.marked_fit cap v
  rw [PaddedIndex.marked,← val] at fit
  obtain ⟨ys,f,sz,y,two⟩ := RootTarget.add_run 0 bank.ready len v.val fit
  rw [val] at y
  have three := emit_index v 0 bank.ready sz y
  have home := bank.valid.neighbours 4 (by decide)
  have link := branch (fun _ => Control.branch (RootTarget.add k v.val) (fun _ => scanner))
    (quiet one) (branch (fun _ => scanner) (quiet two) three)
  have result := farther home home link
  unfold v at result
  rw [number] at result
  exact result

theorem index_run (win : Bool) (bank : Bank c k w t 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (writeIndex n a k win) t t true
      (putIndex (idOf n a (deadline k w.length) win) []) := by
  exact index_at win bank cap

def extendRow (M : Transducer r 1) (n a k : Nat) (win : Bool) :=
  (M.chain (FixedOutput.machine 1 (header win))).chain (writeIndex n a k win).runOn

theorem append_row (win : Bool) (first : M.FirstHalt w b)
    (pos : (M.run w b).input = 0) (head : (M.run w b).head = offset c 5 w)
    (bank : Bank c k w (M.run w b).tape 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    let N := extendRow M n a k win
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
      (N.run w d).tape = (M.run w b).tape ∧
      N.output w d = M.output w b ++ row n a (deadline k w.length) win ∧
      N.space w d = M.space w b := by
  obtain ⟨h,out,space,eq⟩ := FixedOutput.chain_word (header win) first
  obtain ⟨d,halt,last,o,peak⟩ := chain_run (index_run win bank cap) h
    (by rw [eq]; exact pos) (by rw [eq]; exact head) (by rw [eq])
  rw [out,List.append_assoc] at o
  refine ⟨d,halt,?_,?_,?_,o,peak.trans space⟩
  all_goals unfold extendRow; rw [last]; rfl

def machine (D : Machine n a) (c k : Nat) :=
  extendRow (extendRow (RootComplete.machine D c k) n a k true) n a k false

/-- At the first halt, the extended bank is exactly as it was after the root. -/
theorem before_claims (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let M := RootComplete.machine D c k
      let N := machine D c k
      let H := deadline k w.length
      ceiling n a H < 2^widthAt c w ∧
      ∃ b d, M.FirstHalt w b ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take (endCut n a H) ∧
        (N.output w d).length = endCut n a H ∧
        streamedWord D k w = N.output w d ++ remaining D (D.circle H w) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
        (N.run w d).tape = (M.run w b).tape ∧ Bank c k w (N.run w d).tape 0 ∧
        N.space w d = M.space w b ∧
        N.space w d ≤ (4+6*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := RootComplete.after_row D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,_,_,b,_,_,hb,out,pos,head,_,bank,_,_,bound⟩ := all w
  obtain ⟨j,hj,p,h,t,o,s⟩ := append_row true hb pos head bank cap
  obtain ⟨d,hd,cursor,home,tape,word,space⟩ :=
    append_row false hj p h (c := c) (k := k) (by rw [t]; exact bank) cap
  rw [o,out] at word
  obtain ⟨take,len,drop⟩ := exact_prefix D k w
  have written := word.trans take.symm
  have same := tape.trans t
  have peak := space.trans s
  refine ⟨cap,b,d,hb,hd,written,(congrArg List.length word).trans len,?_,cursor,home,same,
    ?_,peak,Nat.le_trans (Nat.le_of_eq peak) bound⟩
  · unfold machine
    rw [written,← drop,List.take_append_drop]
  · unfold machine
    rw [same]
    exact bank

theorem logSpace_prefix (D : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (encodeGame (instanceAt D k w)).take
      (endCut n a (deadline k w.length))) := by
  obtain ⟨c,all⟩ := before_claims D k
  refine ⟨_,1,machine D c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,_,d,_,halt,out,_,_,_,_,_,_,_,bound⟩ := all w
  rw [streamedWord_eq] at out
  exact ⟨d,halt,bound,out⟩

end ATL.Complexity.SinkRows
