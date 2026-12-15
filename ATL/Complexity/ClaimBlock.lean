import ATL.Complexity.PositiveTarget

/-! Complete emission of both the initial and positive-time claim slices. -/
namespace ATL.Complexity.ClaimBlock
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {n a H k c : Nat} {w : Word} {t : Tape}

def index (q : Fin (ChallengeRows.count H)) (y : Fin (cellCount n a)) :=
  (states n a H).encode (PositiveTarget.node q ((cells n a).decode y))

def start (n a H : Nat) := 3 + SeedBlock.count n a H

theorem number (q : Fin (ChallengeRows.count H)) (y : Fin (cellCount n a)) :
    (index q y).val = start n a H + cellCount n a * q.val + y.val := by
  rw [index,PositiveTarget.node,ClaimAdvance.claim_number,Numbering.encode_decode,
    Fin.val_succ,Nat.mul_succ]
  have e : Circular.width H * (ChallengeRows.time q).val + (ChallengeRows.address q).val =
      q.val := Nat.div_add_mod _ _
  have f := congrArg (fun j => cellCount n a * j) e
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (cellCount n a) (Circular.width H)] at f
  unfold start SeedBlock.count
  omega

theorem later_interval (n a H : Nat) :
    (SeedBlock.later n a H).map Fin.val =
      List.range' (start n a H) (ChallengeRows.count H * cellCount n a) := by
  unfold SeedBlock.later
  rw [List.map_flatMap]
  simp only [SeedBlock.interval,Fin.val_succ,Nat.mul_succ]
  have eq (h : Fin H) : 3 + (SeedBlock.count n a H * h.val + SeedBlock.count n a H) =
      start n a H + SeedBlock.count n a H * h.val := by unfold start; omega
  simp only [eq]
  rw [ClaimRows.blocks,ChallengeRows.count,Nat.mul_assoc]
  rfl

theorem ordered (n a H : Nat) :
    (List.finRange (ChallengeRows.count H)).flatMap (fun q =>
      (List.finRange (cellCount n a)).map (index q)) = SeedBlock.later n a H := by
  apply ClaimRows.same_ids
  rw [later_interval,List.map_flatMap]
  simp only [List.map_map,Function.comp_def,number,ClaimRows.consecutive_map]
  exact ClaimRows.blocks _ _ _

def groupBits (D : Machine n a) (q : Fin (ChallengeRows.count H)) :=
  (List.finRange (cellCount n a)).flatMap fun y =>
    PositiveTarget.bits D q ((cells n a).decode y)

def bits (D : Machine n a) (H : Nat) :=
  (List.finRange (ChallengeRows.count H)).flatMap (groupBits D)

theorem canonical (D : Machine n a) (G : Board n a H) :
    SeedBlock.rows D G (SeedBlock.later n a H) = bits D H := by
  rw [← ordered]
  simp only [SeedBlock.rows,List.flatMap_assoc,List.flatMap_map,index,PositiveTarget.canonical,
    bits]
  rfl

def remaining (D : Machine n a) (G : Board n a H) :=
  SeedBlock.rows D G (ChallengeRows.indices n a H) ++ payload

theorem split (D : Machine n a) (G : Board n a H) :
    SeedBlock.remaining D G = bits D H ++ remaining D G := by
  rw [SeedBlock.remaining,remaining,← canonical D G]
  unfold SeedBlock.rows
  rw [List.flatMap_append,List.append_assoc]

theorem length (D : Machine n a) (H : Nat) :
    (bits D H).length = ChallengeRows.count H * cellCount n a * FirstClaim.size n a H := by
  rw [bits,RootBatch.length_fixed _ _ (cellCount n a * FirstClaim.size n a H),
    List.length_finRange,← Nat.mul_assoc]
  intro q
  rw [groupBits,RootBatch.length_fixed _ _ (FirstClaim.size n a H),List.length_finRange]
  intro y
  exact PositiveTarget.length _ _ _

def group (D : Machine n a) (k : Nat) :=
  series (fun y => PositiveTarget.program D k ((cells n a).decode y))
    (List.finRange (cellCount n a))

def program (D : Machine n a) (k : Nat) := RootLoop.walk (group D k) (PairLimit.program k)

theorem run (D : Machine n a) (bank : Bank c k w t 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program D k) t t true (bits D (deadline k w.length)) := by
  apply RootLoop.run_with (R := group D k) (fields := groupBits D) _ (PairLimit.boundary cap) bank
  intro q u s
  exact series_run _ _ _ (fun y => PositiveTarget.row_run D q ((cells n a).decode y) s cap)

def cut (n a H : Nat) :=
  SinkRows.endCut n a H + claims n a H * FirstClaim.size n a H

def machine (D : Machine n a) (c k : Nat) :=
  (SeedBlock.machine D c k).chain (program D k).runOn

/-- The suffix starts at the challenge block. No input lookup occurs in the positive-time loop. -/
theorem after_claims (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let M := SeedBlock.machine D c k
      let N := machine D c k
      let H := deadline k w.length
      ceiling n a H < 2^widthAt c w ∧
      ∃ b d, M.FirstHalt w b ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take (cut n a H) ∧
        (N.output w d).length = cut n a H ∧
        streamedWord D k w = N.output w d ++ remaining D (D.circle H w) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
        (N.run w d).tape = (M.run w b).tape ∧ Bank c k w (N.run w d).tape 0 ∧
        N.space w d = M.space w b ∧
        N.space w d ≤ (4+6*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := SeedBlock.after_zero D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,_,b,_,hb,_,len,full,pos,head,_,bank,_,bound⟩ := all w
  obtain ⟨d,h,last,out,peak⟩ := chain_run (run D bank cap) hb pos head rfl
  rw [split,← List.append_assoc,← out] at full
  have sz := congrArg List.length out
  rw [List.length_append,len,length] at sz
  have total : SeedBlock.cut n a (deadline k w.length) +
      ChallengeRows.count (deadline k w.length) * cellCount n a * FirstClaim.size n a (deadline k w.length) =
      cut n a (deadline k w.length) := by
    unfold SeedBlock.cut cut claims SeedBlock.count ChallengeRows.count
    rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc (deadline k w.length)]
    omega
  rw [total] at sz
  refine ⟨cap,b,d,hb,h,?_,sz,full,?_,?_,?_,?_,peak,Nat.le_trans (Nat.le_of_eq peak) bound⟩
  · unfold machine
    rw [← sz,full,List.take_left]
  all_goals unfold machine; rw [last]; simp only [cell]
  exact bank

theorem logSpace_prefix (D : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (encodeGame (instanceAt D k w)).take
      (cut n a (deadline k w.length))) := by
  obtain ⟨c,all⟩ := after_claims D k
  refine ⟨_,1,machine D c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,_,d,_,halt,out,_,_,_,_,_,_,_,bound⟩ := all w
  rw [streamedWord_eq] at out
  exact ⟨d,halt,bound,out⟩

end ATL.Complexity.ClaimBlock
