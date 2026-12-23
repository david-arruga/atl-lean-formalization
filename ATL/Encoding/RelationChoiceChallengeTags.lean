import ATL.Encoding.RelationChoicePositiveScan

/-! The final part of the table consists of three branches per challenge,
each with two pins and one indexed question. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags
open ATL.Complexity ClaimGame Vertex Rows
open ClaimGame.Stream StateRows
variable {n a H : Nat}

def ids (j : Fin (ChallengeRows.count H)) (x : Fin (tripleCount n a)) (u : Fin 3) :=
  let s := StateRows.challenge j x
  let i := (ClaimGame.choices s).decode u
  [Pins.source s i false,Pins.source s i true,Questions.source s u]

theorem start (n a H : Nat) :
    PositiveTags.stop n a H =
      tagStart n a H + 3*(rootCount n a H + 2 + claims n a H * tripleCount n a) := by
  have e := PositiveTags.remaining n a H
  unfold vertexCount entryCount at e
  unfold tagStart
  omega

theorem triple (j : Fin (ChallengeRows.count H)) (x : Fin (tripleCount n a)) (u : Fin 3) :
    (ids (n := n) (a := a) j x u).map Fin.val =
      List.range' (PositiveTags.stop n a H + (tripleCount n a*9)*j.val + 9*x.val + 3*u.val) 3 := by
  simp only [ids,List.map_cons,List.map_nil,Pins.source_val,start]
  have e := StateRows.challenge_tag (n := n) (a := a) j x u
  unfold tagId at e
  erw [Questions.source_val,tagId,e]
  rw [show tripleCount n a * 9 * j.val = 9*(tripleCount n a*j.val) by ac_rfl]
  simp [List.range'] <;> omega

def group (j : Fin (ChallengeRows.count H)) (x : Fin (tripleCount n a)) :=
  (List.finRange 3).flatMap (ids (n := n) (a := a) j x)

def indices (n a : Nat) (j : Fin (ChallengeRows.count H)) :=
  (List.finRange (tripleCount n a)).flatMap (group (n := n) (a := a) j)

def allIds (n a H : Nat) :=
  (List.finRange (ChallengeRows.count H)).flatMap (indices n a)

theorem interval (n a H : Nat) :
    (allIds n a H).map Fin.val = List.range' (PositiveTags.stop n a H) (challenges n a H * 9) := by
  rw [ChallengeRows.block_size,Nat.mul_assoc]
  simp only [allIds,indices,group,List.map_flatMap,triple,ClaimRows.blocks]

theorem schedule (n a H : Nat) :
    (List.finRange (vertexCount n a H)).drop (PositiveTags.stop n a H) = allIds n a H := by
  apply ClaimRows.same_ids
  rw [drop_eq,interval,PositiveTags.remaining,Nat.add_sub_cancel_left]

theorem empty (n a : Nat) : allIds n a 0 = [] := rfl

variable (M : Machine n a) (B : ClaimGame.Board n a H)

def block := (allIds n a H).flatMap (Rows.row (sideGraph M B false))

def written := PositiveTags.written M B ++ block M B

def rest :=
  let Y := sideGraph M B true
  [true] ++ putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split : output M B = written M B ++ rest M B := by
  rw [PositiveTags.split,PositiveTags.rest,schedule]
  simp only [written,block,rest,List.append_assoc]

end ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags
