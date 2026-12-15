import ATL.Complexity.SeedRows

/-! Factor the full time-zero slice and emit it with a single address loop. -/
namespace ATL.Complexity.SeedBlock
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {n a H k c : Nat} {w : Word} {t : Tape}

def state (h : Fin (H+1)) (i : Circular.Index H) (q : Fin (cellCount n a)) :=
  (states n a H).encode (.claim h i ((cells n a).decode q))

def slice (n a : Nat) (h : Fin (H+1)) :=
  (List.finRange (Circular.width H)).flatMap fun i =>
    (List.finRange (cellCount n a)).map (state h i)

def count (n a H : Nat) := Circular.width H * cellCount n a

theorem interval (n a : Nat) (h : Fin (H+1)) :
    (slice n a h).map Fin.val = List.range' (3+count n a H*h.val) (count n a H) := by
  unfold slice count
  simp only [List.map_flatMap,List.map_map,Function.comp_def,state,ClaimAdvance.claim_number,
    Numbering.encode_decode,← Nat.add_assoc,ClaimRows.consecutive_map]
  exact ClaimRows.blocks _ _ _

theorem ordered (n a H : Nat) :
    (List.finRange (H+1)).flatMap (slice n a) = ClaimRows.indices n a H := by
  apply ClaimRows.same_ids
  rw [ClaimRows.interval,List.map_flatMap]
  simp only [interval]
  exact ClaimRows.blocks _ _ _

def later (n a H : Nat) :=
  (List.finRange H).flatMap fun h => slice n a h.succ

theorem split_ids (n a H : Nat) :
    ClaimRows.indices n a H = slice n a (0 : Fin (H+1)) ++ later n a H := by
  rw [← ordered,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
  rfl

def bits (D : Machine n a) (H : Nat) (w : Word) :=
  (List.finRange (Circular.width H)).flatMap (SeedRows.bits D w (H := H))

def rows (D : Machine n a) (G : Board n a H) (ids : List (StateId n a H)) :=
  ids.flatMap fun (j : StateId n a H) => ((input D G).rows j).bits

theorem canonical (D : Machine n a) (H : Nat) (w : Word) :
    rows D (D.circle H w) (slice n a (0 : Fin (H+1))) = bits D H w := by
  unfold rows slice
  simp only [List.flatMap_assoc,List.flatMap_map,state,FirstClaim.canonical]
  rfl

def remaining (D : Machine n a) (G : Board n a H) :=
  rows D G (later n a H ++ ChallengeRows.indices n a H) ++ payload

theorem split (D : Machine n a) (H : Nat) (w : Word) :
    SinkRows.remaining D (D.circle H w) = bits D H w ++ remaining D (D.circle H w) := by
  change rows D (D.circle H w) (ClaimRows.indices n a H ++ ChallengeRows.indices n a H) ++
    payload = _
  rw [split_ids,List.append_assoc,← canonical,remaining]
  unfold rows
  rw [List.flatMap_append,List.append_assoc]

theorem length (D : Machine n a) (H : Nat) (w : Word) :
    (bits D H w).length = count n a H * FirstClaim.size n a H := by
  unfold bits count
  rw [RootBatch.length_fixed _ _ _ (SeedRows.length D w (H := H)),List.length_finRange,
    ← Nat.mul_assoc (Circular.width H) (cellCount n a) (FirstClaim.size n a H)]

def program (D : Machine n a) (k : Nat) := RootLoop.walk (SeedRows.program D k) (RootLoop.test k)

theorem run (D : Machine n a) (bank : Bank c k w t 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program D k) t t true (bits D (deadline k w.length) w) :=
  RootLoop.run_with (fields := SeedRows.bits D w) (R := SeedRows.program D k)
    (fun i _ s => SeedRows.run D i s cap) (RootLoop.width_boundary cap) bank

def cut (n a H : Nat) :=
  SinkRows.endCut n a H + count n a H * FirstClaim.size n a H

def machine (D : Machine n a) (c k : Nat) :=
  (SinkRows.machine D c k).chain (program D k).runOn

/-- Start at the sink boundary so the first two claims are emitted exactly once. -/
theorem after_zero (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let M := SinkRows.machine D c k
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
  obtain ⟨c,all⟩ := SinkRows.before_claims D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,_,b,_,hb,_,len,full,pos,head,_,bank,_,bound⟩ := all w
  obtain ⟨d,h,last,out,peak⟩ := chain_run (run D bank cap) hb pos head rfl
  rw [split,← List.append_assoc,← out] at full
  have sz := congrArg List.length out
  rw [List.length_append,len,length] at sz
  refine ⟨cap,b,d,hb,h,?_,sz,full,?_,?_,?_,?_,peak,Nat.le_trans (Nat.le_of_eq peak) bound⟩
  · unfold cut machine
    rw [← sz,full,List.take_left]
  all_goals unfold machine; rw [last]; simp only [cell]
  exact bank

theorem logSpace_prefix (D : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (encodeGame (instanceAt D k w)).take
      (cut n a (deadline k w.length))) := by
  obtain ⟨c,all⟩ := after_zero D k
  refine ⟨_,1,machine D c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,_,d,_,halt,out,_,_,_,_,_,_,_,bound⟩ := all w
  rw [streamedWord_eq] at out
  exact ⟨d,halt,bound,out⟩

end ATL.Complexity.SeedBlock
