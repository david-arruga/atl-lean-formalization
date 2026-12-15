import ATL.Complexity.PairRotate

/-! Emit the three ordered claim references of a challenge. -/
namespace ATL.Complexity.PremiseWriter
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop PairRotate

variable {n a k c m j H : Nat} {w xs : Word} {t : Tape}

def dest (h : Fin H) (i : Circular.Index H) (y : Cell n a) :=
  (states n a H).encode (.claim h.castSucc i y)

theorem number (h : Fin H) (i : Circular.Index H) (y : Cell n a) :
    (dest h i y).val = cellCount n a * pair h i + (3+((cells n a).encode y).val) := by
  rw [dest,ClaimAdvance.claim_number,Fin.val_castSucc,pair,Nat.mul_add,
    ← Nat.mul_assoc (cellCount n a) (Circular.width H),Nat.mul_comm (cellCount n a) (Circular.width H)]
  omega

def center (k : Nat) (y : Cell n a) :=
  Control.branch (IndexMarker.program n a k).farther (fun _ =>
    Control.branch (indexed k (cellCount n a) (3+((cells n a).encode y).val))
      (fun _ => scanner.farther))

theorem center_run (h : Fin (deadline k w.length)) (i : Circular.Index (deadline k w.length))
    (y : Cell n a) (bank : Bank c k w t (pair h i))
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (center k y) t t true (putIndex (dest h i y) []) := by
  obtain ⟨ds,len,val,one⟩ := IndexMarker.load 0 bank.ready cap
  have eq : value ds + cellCount n a * pair h i + (3+((cells n a).encode y).val) =
      PaddedIndex.marked (dest h i y) := by rw [val,PaddedIndex.marked,number,Nat.add_assoc]
  obtain ⟨ys,g,sz,v,two⟩ := indexed_run bank len (cellCount n a) (3+((cells n a).encode y).val)
    (by rw [eq]; exact IndexMarker.marked_fit cap _)
  rw [eq] at v
  have home := bank.valid.neighbours 4 (by decide)
  have load := farther home ((bank.valid.replace ⟨3,by decide⟩ ds len).neighbours 4
    (by decide)) (quiet one)
  have send := farther ((bank.valid.replace ⟨3,by decide⟩ ys sz).neighbours 4
    (by decide)) home (emit_index _ 0 bank.ready sz v)
  exact branch (fun _ => Control.branch (indexed k (cellCount n a) (3+((cells n a).encode y).val))
    (fun _ => scanner.farther)) load (branch (fun _ => scanner.farther) (quiet two) send)

def visitAt (go emit back : Routine) :=
  PairShift.seq go (PairShift.seq emit (PairShift.seq back (pureFlag true)))

theorem visit_run {go emit back : Routine} (s : Bank c k w t j)
    (move : PairShift.Effect c k w go t m)
    (body : ∀ {u}, Bank c k w u m → Call (0 : Position w) (offset c 5 w) emit u u true xs)
    (undo : ∀ {u}, Bank c k w u m → PairShift.Effect c k w back u j) :
    Call (0 : Position w) (offset c 5 w) (visitAt go emit back) t t true xs := by
  obtain ⟨u,f,one,mid,F⟩ := move
  obtain ⟨v,g,three,last,G⟩ := undo mid
  have eq := PairShift.same s last (fun x a b => (G x a b).trans (F x a b))
  subst v
  have ret := branch (fun _ => pureFlag true) three (quiet (pure_exec true (Nat.le_refl _)))
  have out := branch (fun _ => PairShift.seq back (pureFlag true)) (body mid) ret
  simp only [List.append_nil] at out
  exact branch (fun _ => PairShift.seq emit (PairShift.seq back (pureFlag true))) one out

def header : Word := [false,true,false,true,true,true,false]

def bits (h : Fin H) (i : Circular.Index H) (v : Triple n a) :=
  header ++ (putIndex (dest h (Circular.left i) v.1) [] ++
    (putIndex (dest h i v.2.1) [] ++ putIndex (dest h (Circular.right i) v.2.2) []))

def program (k : Nat) (v : Triple n a) :=
  PairShift.seq (series LiveProbe.bit header)
    (PairShift.seq (visitAt (left k) (center k v.1) (right k))
      (PairShift.seq (center k v.2.1) (visitAt (right k) (center k v.2.2) (left k))))

theorem run (h : Fin (deadline k w.length)) (i : Circular.Index (deadline k w.length))
    (v : Triple n a) (bank : Bank c k w t (pair h i))
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program k v) t t true (bits h i v) := by
  have l := visit_run (emit := center k v.1) (back := right k)
    (xs := putIndex (dest h (Circular.left i) v.1) []) bank (left_run h i bank cap)
    (fun s => center_run h _ _ s cap)
    (fun s => by simpa only [Circular.right_left] using right_run h (Circular.left i) s cap)
  have r := visit_run (emit := center k v.2.2) (back := left k)
    (xs := putIndex (dest h (Circular.right i) v.2.2) []) bank (right_run h i bank cap)
    (fun s => center_run h _ _ s cap)
    (fun s => by simpa only [Circular.left_right] using left_run h (Circular.right i) s cap)
  unfold program PairShift.seq
  exact branch _ (LiveProbe.fixed _ _) (branch _ l (branch _ (center_run h i v.2.1 bank cap) r))

theorem canonical (D : Machine n a) (w : Word) (q : Fin (ChallengeRows.count H))
    (x : Fin (tripleCount n a)) :
    ((input D (D.circle H w)).rows (ChallengeRows.index q x)).bits =
      bits (ChallengeRows.time q) (ChallengeRows.address q) ((triples n a).decode x) := by
  rw [row_fields,ChallengeRows.decoded]
  let h := ChallengeRows.time q
  let i := ChallengeRows.address q
  let v := (triples n a).decode x
  let g := fun z : StateId n a H => putIndex z []
  have eq := congrArg (List.flatMap g) (ChallengeRows.premise_order D (D.circle H w) h i v)
  rw [List.flatMap_map,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,
    List.flatMap_nil,List.append_nil] at eq
  exact congrArg (fun l => header ++ l) eq

end ATL.Complexity.PremiseWriter
