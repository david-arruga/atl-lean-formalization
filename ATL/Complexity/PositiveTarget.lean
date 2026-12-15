import ATL.Complexity.PairLimit

/-! Positive-time claims select either Lose or the matching predecessor challenge. -/
namespace ATL.Complexity.PositiveTarget
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {n a H k c j : Nat} {w : Word} {t : Tape}

def base (n a k : Nat) :=
  Control.branch (prepare n a k true) (fun _ =>
    RootTarget.clockAdd k (StateCount.base n a) (StateCount.base n a))

def markedBase (n a H : Nat) := 2^indexWidth (stateCount n a H) + claims n a H

theorem base_eq (n a H : Nat) :
    high n a H true + StateCount.base n a * H + StateCount.base n a = markedBase n a H := by
  rw [Nat.add_assoc,RootChoice.scale_eq,high,if_pos rfl,markedBase,claims,Nat.succ_mul,
    Nat.mul_comm H,Nat.add_assoc]

theorem load (bank : Bank c k w t j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (fit : markedBase n a (deadline k w.length) < 2^widthAt c w) :
    ∃ ys f, ys.length = widthAt c w ∧ value ys = markedBase n a (deadline k w.length) ∧
      Call (0 : Position w) (offset c 5 w) (base n a k).farther t
        (layout (offset c 3 w) ys t) f [] := by
  rw [← base_eq] at fit
  obtain ⟨ds,g,len,val,one⟩ := prepared true bank.ready cap (by omega)
  obtain ⟨ys,f,sz,v,two⟩ := RootTarget.clock_add_run 0 bank.ready len (StateCount.base n a)
    (StateCount.base n a) (by rwa [val])
  rw [val,base_eq] at v
  have full := Exec.branching (fun _ =>
    RootTarget.clockAdd k (StateCount.base n a) (StateCount.base n a)) one two
  exact ⟨ys,f,sz,v,farther (bank.valid.neighbours 4 (by decide))
    ((bank.valid.replace ⟨3,by decide⟩ ys sz).neighbours 4 (by decide)) (quiet full)⟩

def challenge (k : Nat) (x : Fin (tripleCount n a)) :=
  Control.branch (base n a k).farther (fun _ =>
    Control.branch (indexed k (tripleCount n a) (3+x.val)) (fun _ => scanner.farther))

theorem marked_eq (q : Fin (ChallengeRows.count H)) (x : Fin (tripleCount n a)) :
    markedBase n a H + tripleCount n a * q.val + (3+x.val) =
      PaddedIndex.marked (ChallengeRows.index q x) := by
  rw [PaddedIndex.marked,ChallengeRows.number,ChallengeRows.start,markedBase]
  omega

theorem challenge_run (q : Fin (ChallengeRows.count (deadline k w.length)))
    (x : Fin (tripleCount n a)) (bank : Bank c k w t q.val)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (challenge k x) t t true
      (putIndex (ChallengeRows.index q x) []) := by
  have fit := IndexMarker.marked_fit cap (ChallengeRows.index q x)
  rw [← marked_eq] at fit
  obtain ⟨ds,f,len,val,one⟩ := load bank cap (by omega)
  obtain ⟨ys,g,sz,v,two⟩ := indexed_run bank len (tripleCount n a) (3+x.val) (by rwa [val])
  rw [val,marked_eq] at v
  have three := farther ((bank.valid.replace ⟨3,by decide⟩ ys sz).neighbours 4 (by decide))
    (bank.valid.neighbours 4 (by decide)) (emit_index _ 0 bank.ready sz v)
  exact branch (fun _ =>
    Control.branch (indexed k (tripleCount n a) (3+x.val)) (fun _ => scanner.farther))
    one (branch (fun _ => scanner.farther) (quiet two) three)

def agrees (D : Machine n a) (y : Cell n a) (x : Fin (tripleCount n a)) :=
  let v := (triples n a).decode x
  decide (D.localRule v.1 v.2.1 v.2.2 = y)

def destination (D : Machine n a) (q : Fin (ChallengeRows.count H)) (y : Cell n a)
    (x : Fin (tripleCount n a)) :=
  if agrees D y x then ChallengeRows.index q x else SinkRows.idOf n a H false

def field (D : Machine n a) (k : Nat) (y : Cell n a) (x : Fin (tripleCount n a)) :=
  if agrees D y x then challenge k x else SinkRows.writeIndex n a k false

theorem field_run (D : Machine n a) (q : Fin (ChallengeRows.count (deadline k w.length)))
    (y : Cell n a) (x : Fin (tripleCount n a)) (bank : Bank c k w t q.val)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (field D k y x) t t true
      (putIndex (destination D q y x) []) := by
  unfold field destination
  split
  · exact challenge_run q x bank cap
  · exact SinkRows.index_at false bank cap

def node (q : Fin (ChallengeRows.count H)) (y : Cell n a) : Node n a H :=
  .claim (ChallengeRows.time q).succ (ChallengeRows.address q) y

theorem target_eq (D : Machine n a) (G : Board n a H) (q : Fin (ChallengeRows.count H))
    (y : Cell n a) (x : Fin (tripleCount n a)) :
    target D G (node q y) x = destination D q y x := by
  have act : (actions (node q y) (owner (node q y))).decode x rfl =
      (triples n a).decode x := rfl
  unfold target
  rw [act]
  unfold node destination agrees
  simp only [decide_eq_true_eq]
  let rule := (triples n a).decode x
  change (states n a H).encode (if D.localRule rule.1 rule.2.1 rule.2.2 = y then
    .challenge (ChallengeRows.time q) (ChallengeRows.address q) rule else .lose) = _
  split <;> rfl

def bits (D : Machine n a) (q : Fin (ChallengeRows.count H)) (y : Cell n a) :=
  FirstClaim.header n a ++ (List.finRange (tripleCount n a)).flatMap
    (fun x => putIndex (destination D q y x) [])

theorem canonical (D : Machine n a) (G : Board n a H) (q : Fin (ChallengeRows.count H))
    (y : Cell n a) :
    ((input D G).rows ((states n a H).encode (node q y))).bits = bits D q y := by
  rw [row_fields,(states n a H).decode_encode]
  change FirstClaim.header n a ++ (List.finRange (tripleCount n a)).flatMap
    (fun x => putIndex (target D G (node q y) x) []) = _
  have eq : (fun x : Fin (tripleCount n a) => target D G (node q y) x) =
      destination D q y := funext (target_eq D G q y)
  exact congrArg (fun f => FirstClaim.header n a ++ (List.finRange (tripleCount n a)).flatMap
    (fun x => putIndex (f x) [])) eq

def program (D : Machine n a) (k : Nat) (y : Cell n a) :=
  Control.branch (series LiveProbe.bit (FirstClaim.header n a)) (fun _ =>
    series (field D k y) (List.finRange (tripleCount n a)))

theorem row_run (D : Machine n a) (q : Fin (ChallengeRows.count (deadline k w.length)))
    (y : Cell n a) (bank : Bank c k w t q.val)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program D k y) t t true (bits D q y) := by
  exact branch (fun _ => series (field D k y) (List.finRange (tripleCount n a)))
    (LiveProbe.fixed _ _) (series_run (field D k y) (fun x => putIndex (destination D q y x) [])
      _ (fun x => field_run D q y x bank cap))

theorem length (D : Machine n a) (q : Fin (ChallengeRows.count H)) (y : Cell n a) :
    (bits D q y).length = FirstClaim.size n a H := by
  have len : (FirstClaim.header n a).length = tripleCount n a + 4 := by
    simp [FirstClaim.header,putHeader_length]
  rw [bits,List.length_append,len,RootBatch.length_fixed _ _ (indexWidth (stateCount n a H)),
    List.length_finRange]
  · rfl
  · intro x; rw [putIndex_length]; rfl

end ATL.Complexity.PositiveTarget
