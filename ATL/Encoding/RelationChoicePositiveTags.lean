import ATL.Encoding.RelationChoiceSeedScan

/-! Index positive claims by the time and address of their possible
challenge. A failed local rule goes to Lose without changing sides. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags
open ATL.Complexity ClaimGame Vertex Rows
open ClaimGame.Stream StateRows
variable {n a H : Nat}

def pair (j : Fin (ChallengeRows.count H)) : Fin (PairTraversal.count H) :=
  ⟨Circular.width H + j.val,by
    unfold PairTraversal.count
    rw [Nat.succ_mul,Nat.add_comm]
    exact Nat.add_lt_add_right j.isLt _⟩

theorem coords (j : Fin (ChallengeRows.count H)) :
    PairTraversal.coords H (pair j).val =
      ((ChallengeRows.time j).val+1,(ChallengeRows.address j).val) := by
  have e : (pair j).val = Circular.width H * ((ChallengeRows.time j).val+1) +
      (ChallengeRows.address j).val := by
    rw [Nat.mul_succ]
    have h : Circular.width H * (ChallengeRows.time j).val +
        (ChallengeRows.address j).val = j.val := Nat.div_add_mod _ _
    unfold pair
    dsimp only
    omega
  rw [e,PairTraversal.coords_index _ _ _ (ChallengeRows.address j).isLt]

theorem time (j : Fin (ChallengeRows.count H)) :
    ClaimRows.time (pair j) = (ChallengeRows.time j).succ :=
  Fin.ext (congrArg Prod.fst (coords j))

theorem address (j : Fin (ChallengeRows.count H)) :
    ClaimRows.address (pair j) = ChallengeRows.address j :=
  Fin.ext (congrArg Prod.snd (coords j))

def ids (n a H : Nat) :=
  (List.finRange (ChallengeRows.count H)).flatMap fun j =>
    SeedTags.indices n a (pair (H := H) j)

def stop (n a H : Nat) := SeedScan.stop n a H + ChallengeRows.count H * SeedScan.span n a

theorem interval (n a H : Nat) :
    (ids n a H).map Fin.val = List.range' (SeedScan.stop n a H)
      (ChallengeRows.count H * SeedScan.span n a) := by
  simp only [ids,List.map_flatMap,SeedScan.pair_interval,pair,
    Nat.mul_add (SeedScan.span n a) (Circular.width H),
    Nat.mul_comm (SeedScan.span n a) (Circular.width H),← Nat.add_assoc]
  exact ClaimRows.blocks _ _ _

theorem remaining (n a H : Nat) :
    vertexCount n a H = stop n a H + challenges n a H * 9 := by
  rw [SeedScan.remaining,stop,ChallengeRows.count,Nat.mul_assoc H (Circular.width H) (SeedScan.span n a)]

theorem schedule (n a H : Nat) :
    let xs := List.finRange (vertexCount n a H)
    xs.drop (SeedScan.stop n a H) = ids n a H ++ xs.drop (stop n a H) := by
  intro xs
  apply ClaimRows.same_ids
  unfold xs
  rw [List.map_append,interval,drop_eq,drop_eq,stop,List.range'_append_1]
  have e := remaining n a H
  unfold stop at e
  congr 1
  omega

variable (M : Machine n a) (B : ClaimGame.Board n a H)

def valid (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) :=
  let v := (ClaimGame.triples n a).decode u
  decide (M.localRule v.1 v.2.1 v.2.2 = (cells n a).decode x)

theorem target (j : Fin (ChallengeRows.count H)) (x : Fin (cellCount n a))
    (u : Fin (tripleCount n a)) :
    ClaimGame.step M B (StateRows.claim (pair j) x) ((ClaimGame.triples n a).decode u) =
      if valid M x u then StateRows.challenge j u else .lose := by
  unfold StateRows.claim
  rw [time,address]
  simp only [valid,decide_eq_true_eq]
  rfl

theorem next_val (j : Fin (ChallengeRows.count H)) (x : Fin (cellCount n a))
    (u : Fin (tripleCount n a)) (b : Bool) :
    (Pins.nextId M B (StateRows.claim (pair j) x) ((ClaimGame.triples n a).decode u) b).val =
      if valid M x u then
        3*(3 + claims n a H + tripleCount n a*j.val + u.val) + b.toNat
      else 6 + b.toNat := by
  erw [Pins.next_val,target]
  split
  · have e := ChallengeRows.number (n := n) (a := a) j u
    change 3 * (ChallengeRows.index j u).val + _ = _
    rw [e]
    rfl
  · rfl

def destination (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) (b : Bool) :
    Addressed.Address :=
  if valid M x u then
    {(challengePlan (n := n) (a := a) u).question with bias := 9 + 4*(3*cellCount n a) + 3*u.val + b.toNat}
  else Pins.terminalAddress true b

theorem destination_eq (j : Fin (ChallengeRows.count H)) (x : Fin (cellCount n a))
    (u : Fin (tripleCount n a)) (b : Bool) :
    (Pins.nextId M B (StateRows.claim (pair j) x) ((ClaimGame.triples n a).decode u) b).val =
      (destination M x u b).eval n a H j.val := by
  rw [next_val,destination]
  split
  · have e := (challenge_ok (n := n) (a := a) j u).ask
    rw [id_val] at e
    have num : ((states n a H).encode (StateRows.challenge j u)).val =
        3 + claims n a H + tripleCount n a*j.val + u.val := ChallengeRows.number j u
    rw [num] at e
    simp only [challengePlan,Addressed.Address.eval] at e ⊢
    omega
  · simp [Pins.terminalAddress,Terminal.start,Addressed.Address.eval]

end ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags
