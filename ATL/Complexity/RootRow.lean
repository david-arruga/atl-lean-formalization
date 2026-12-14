import ATL.Complexity.RootIndex

/-! The first row up to the start of its binary successor list. -/
namespace ATL.Complexity.RootRow
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream ClaimAddress

variable {n a H k c : Nat} {w : Word} {t : Tape}

def coefficient (n a : Nat) := 4 * ((3+a)*n)

theorem count_eq (n a H : Nat) :
    rootCount n a H = coefficient n a * H + coefficient n a := by
  unfold rootCount Circular.width coefficient
  grind

def fields (n a H : Nat) : Word :=
  [false] ++ putHeader (rootCount n a H) [] ++ [true,false]

theorem fields_length (n a H : Nat) : (fields n a H).length = rootCount n a H + 4 := by
  simp only [fields,List.length_append,putHeader_length,List.length_cons,List.length_nil]
  omega

def successors (D : Machine n a) (G : Board n a H) : Word :=
  (List.finRange (ownerCount (Node.root : Node n a H))).flatMap
    (fun u => putIndex (target D G .root u) [])

theorem row_split (D : Machine n a) (G : Board n a H) :
    ((input D G).rows ((states n a H).encode .root)).bits =
      fields n a H ++ successors D G := by
  rw [row_fields]
  rw [(states n a H).decode_encode,fields,List.append_assoc [false] _ [true,false]]
  rfl

theorem table_split (D : Machine n a) (G : Board n a H) :
    ∃ tail : Word, ((rowBlock 2 1 (stateCount n a H)).seq (stateCount n a H)).bits
      (input D G).rows = fields n a H ++ successors D G ++ tail := by
  have e := Block.seq_bits (rowBlock 2 1 (stateCount n a H)) (stateCount n a H) (input D G).rows
  rw [← ChallengeRows.all_indices] at e
  simp only [ChallengeRows.initial,List.cons_append,List.flatMap_cons] at e
  exact ⟨_,e.trans (congrArg (fun l => l ++ _) (row_split D G))⟩

def start (Q : Nat) := 5+(Q+1)+indexWidth Q

/-- Identify the next field and retain the actual successor list for the following stage. -/
theorem split_stream (D : Machine n a) (k : Nat) (w : Word) :
    let H := deadline k w.length
    let L := start (stateCount n a H)
    let word := streamedWord D k w
    ∃ tail : Word, word = word.take L ++ fields n a H ++
      successors D (D.circle H w) ++ tail := by
  intro H L word
  obtain ⟨tail,table⟩ := table_split D (D.circle H w)
  have size : (FixedOutput.headers ++ putHeader (stateCount n a H) [] ++
      putIndex ((states n a H).encode .root) []).length = L := by
    rw [List.length_append,List.length_append,putHeader_length,putIndex_length]
    simp [L,start,FixedOutput.headers,putHeader]
  have frame : word = (FixedOutput.headers ++ putHeader (stateCount n a H) [] ++
      putIndex ((states n a H).encode .root) []) ++
      ((rowBlock 2 1 (stateCount n a H)).seq (stateCount n a H)).bits
        (input D (D.circle H w)).rows ++ payload := by
    unfold word
    rw [FixedOutput.split_stream,FixedOutput.middle,← List.append_assoc,← List.append_assoc]
    rfl
  rw [frame,table,List.append_assoc _ _ payload, List.take_append_of_le_length
    (Nat.le_of_eq size.symm),← size,List.take_length]
  exact ⟨tail ++ payload,by simp only [List.append_assoc]⟩

theorem prefix_eq (D : Machine n a) (k : Nat) (w : Word) :
    let H := deadline k w.length
    let L := start (stateCount n a H)
    let word := streamedWord D k w
    word.take (L + (rootCount n a H + 4)) = word.take L ++ fields n a H := by
  intro H L word
  obtain ⟨tail,eq⟩ := split_stream D k w
  have len : (word.take L ++ fields n a H).length = L + (rootCount n a H + 4) := by
    have le : L ≤ word.length := by
      unfold word
      rw [FixedOutput.split_stream,FixedOutput.middle]
      simp only [List.length_append]
      change L ≤ FixedOutput.headers.length + ((putHeader (stateCount n a H) []).length +
        ((putIndex ((states n a H).encode .root) []).length + _)) + _
      rw [putHeader_length,putIndex_length]
      have h : FixedOutput.headers.length = 5 := rfl
      unfold L start
      omega
    rw [List.length_append,List.length_take,Nat.min_eq_left le,fields_length]
  rw [← len]
  exact (congrArg (List.take (word.take L ++ fields n a H).length) eq).trans
    (by rw [List.append_assoc (word.take L ++ fields n a H),
      List.take_append_of_le_length (Nat.le_refl _),List.take_length])

def prepare (n a k : Nat) :=
  StateCount.affine (4-ClockRound.target k) 1 (4-addressSlot k)
    (coefficient n a) (coefficient n a)

/-- The clock is the source. Only scratch slot 3 may differ on exit. -/
theorem load (i : Position w) (s : ClaimInit.Ready c k w t 0 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    ∃ u ds f, StateCount.Run c i (prepare n a k) t u f ∧
      Valid c 5 w u ∧ ds.length = widthAt c w ∧ Stores u (offset c 3 w) ds ∧
      value ds = rootCount n a (deadline k w.length) ∧ Transfer.Unchanged c 3 3 w t u := by
  obtain ⟨hs,len,clock,hval⟩ := s.clock
  obtain ⟨zs,sz,addr,zero⟩ := s.counters.addressData
  have eq := RegisterLoop.zero_digits zs zero
  rw [sz] at eq
  subst zs
  have data : StateCount.Data c (ClockRound.target k) 3 (addressSlot k) w t
      hs (Multiply.cleared c w) :=
    ⟨⟨s.counters.valid,len,List.length_replicate,clock,s.counters.scratch⟩,sz,addr⟩
  have fit : rootCount n a (deadline k w.length) < 2^widthAt c w := by
    unfold ceiling at cap
    omega
  have z : value (Multiply.cleared c w) = 0 := Transfer.zeros _
  obtain ⟨u,ds,f,run,d,val,frame⟩ := StateCount.affine_run i
    (StateCount.placement k).2.2.toPositions data (coefficient n a) (coefficient n a)
    (by rw [z,Nat.zero_add,hval,← count_eq]; exact fit)
  rw [z,Nat.zero_add,hval,← count_eq] at val
  exact ⟨u,ds,f,run,d.valid,d.targetWidth,d.target,val,frame⟩

variable {r b : Nat} {M : Transducer r 1}

def appendCount (M : Transducer r 1) (n a k : Nat) :=
  (M.chain (prepare n a k).runOn).chain (UnaryOutput.machine 1)

theorem count_run (first : M.FirstHalt w b) (head : (M.run w b).head = offset c 4 w)
    (ready : ClaimInit.Ready c k w (M.run w b).tape 0 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    let N := appendCount M n a k
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = offset c 4 w ∧ (N.run w d).tape = (M.run w b).tape ∧
      N.output w d = M.output w b ++ putHeader (rootCount n a (deadline k w.length)) [] ∧
      N.space w d = M.space w b := by
  obtain ⟨u,ds,f,run,valid,len,stored,val,frame⟩ := load (M.run w b).input ready cap
  obtain ⟨s,h,eq,out,space⟩ := Exec.chain_run run first rfl head rfl
  obtain ⟨d,_,halt,cursor,home,tape,o,peak⟩ := UnaryOutput.header_run h
    (c := c) (h := 4) (by rw [eq]; rfl) (by decide : 3 < 4) (by decide : 4 < 5)
    (by rw [eq]; exact valid) len (by rw [eq]; exact stored)
  rw [eq] at tape cursor
  have same := ClaimAddress.restore ready.counters.scratch (RegisterLoop.cleared_target c 3 w u)
    frame (UnaryOutput.clear_frame stored len)
  rw [out,val] at o
  exact ⟨d,halt,cursor,home,tape.trans same,o,peak.trans space⟩

def machine (n a c k : Nat) :=
  (appendCount ((RootIndex.machine n a c k).chain (FixedOutput.machine 1 [false]))
    n a k).chain (FixedOutput.machine 1 [true,false])

/-- From blank tape to the first successor field, with the original bank available. -/
theorem before_successors (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let I := ClaimInit.machine c k
      let N := machine n a c k
      let H := deadline k w.length
      let L := start (stateCount n a H) + (rootCount n a H + 4)
      ceiling n a H < 2^widthAt c w ∧
      ∃ v d, I.FirstHalt w v ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take L ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 4 w ∧
        (N.run w d).tape = (I.run w v).tape ∧
        ClaimInit.Ready c k w (N.run w d).tape 0 0 ∧
        N.space w d = I.space w v ∧
        N.space w d ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := RootIndex.before_rows D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,v,b,hv,hb,out,pos,head,tape,ready,space,bound⟩ := all w
  obtain ⟨first,o,s,eq⟩ := FixedOutput.chain_word [false] hb
  obtain ⟨j,hj,cursor,home,same,word,budget⟩ := count_run first
    (c := c) (k := k) (by rw [eq]; exact head) (by rw [eq]; exact ready) cap
  obtain ⟨halt,written,peak,last⟩ := FixedOutput.chain_word [true,false] hj
  rw [word,o,out] at written
  have total := peak.trans (budget.trans s)
  refine ⟨cap,v,_,hv,halt,?_,?_,?_,?_,?_,total.trans space,
    Nat.le_trans (Nat.le_of_eq total) bound⟩
  · rw [prefix_eq]
    exact written.trans (by simp only [fields,List.append_assoc]; rfl)
  all_goals unfold machine; rw [last]; simp only [cursor,home,same,eq]
  · exact pos
  · exact tape
  · exact ready

end ATL.Complexity.RootRow
