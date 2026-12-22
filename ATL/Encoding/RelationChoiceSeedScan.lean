import ATL.Encoding.RelationChoiceSeedTags

/-! Initial claims occupy one complete circular sweep. The per-pair
interval also applies at positive times. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget StateRows NestedAddress
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length

def pair (i : Circular.Index H) : Fin (PairTraversal.count H) :=
  ⟨i.val,by
    unfold PairTraversal.count
    rw [Nat.succ_mul]
    have := i.isLt
    omega⟩

theorem time (i : Circular.Index H) : ClaimRows.time (pair i) = 0 :=
  Fin.ext (Nat.div_eq_of_lt i.isLt)

theorem address (i : Circular.Index H) : ClaimRows.address (pair i) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

def span (n a : Nat) := cellCount n a * (tripleCount n a * 3)

theorem triple (q : Fin (PairTraversal.count H)) (x : Fin (cellCount n a))
    (u : Fin (tripleCount n a)) :
    (SeedTags.ids (n := n) (a := a) q x u).map Fin.val =
      List.range' (TerminalTags.stop n a H + span n a*q.val +
        tripleCount n a*3*x.val + 3*u.val) 3 := by
  simp only [SeedTags.ids,List.map_cons,List.map_nil,Pins.source_val,
    TerminalTags.stop,RootTags.stop]
  have e := StateRows.claim_tag (n := n) (a := a) q x u
  unfold tagId at e
  erw [Questions.source_val,tagId,e]
  have arith (r t C T j y v : Nat) :
      [t + (3*(r+2+(T*(C*j+y)+v))+0),t + (3*(r+2+(T*(C*j+y)+v))+1),
       t + (3*(r+2+(T*(C*j+y)+v))+2)] =
        List.range' (t+r*3+6+C*(T*3)*j+T*3*y+3*v) 3 := by
    rw [show C*(T*3)*j = 3*(T*(C*j)) by ac_rfl,show T*3*y = 3*(T*y) by ac_rfl,
      Nat.mul_add T (C*j) y]
    simp [List.range'] <;> omega
  exact arith (rootCount n a H) (tagStart n a H) (cellCount n a) (tripleCount n a) q.val x.val u.val

theorem pair_interval (n a : Nat) (q : Fin (PairTraversal.count H)) :
    (SeedTags.indices n a q).map Fin.val =
      List.range' (TerminalTags.stop n a H + span n a*q.val) (span n a) := by
  simp only [SeedTags.indices,List.map_flatMap,triple,ClaimRows.blocks]
  rfl

def ids (n a H : Nat) :=
  (List.finRange (Circular.width H)).flatMap fun i => SeedTags.indices n a (pair (H := H) i)

def stop (n a H : Nat) := TerminalTags.stop n a H + Circular.width H * span n a

theorem interval (n a H : Nat) :
    (ids n a H).map Fin.val =
      List.range' (TerminalTags.stop n a H) (Circular.width H * span n a) := by
  simp only [ids,List.map_flatMap,pair_interval]
  exact ClaimRows.blocks _ _ _

theorem remaining (n a H : Nat) :
    vertexCount n a H = stop n a H + H * (Circular.width H * span n a) +
      challenges n a H * 9 := by
  unfold vertexCount stop TerminalTags.stop RootTags.stop tagStart entryCount claims span
  generalize stateCount n a H = S
  generalize challenges n a H = K
  generalize rootCount n a H = R
  generalize Circular.width H = W
  generalize cellCount n a = C
  generalize tripleCount n a = T
  simp only [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc]
  omega

theorem zero_end (n a : Nat) : stop n a 0 = vertexCount n a 0 := by
  simpa [challenges] using (remaining n a 0).symm

theorem schedule (n a H : Nat) :
    let xs := List.finRange (vertexCount n a H)
    xs.drop (TerminalTags.stop n a H) = ids n a H ++ xs.drop (stop n a H) := by
  intro xs
  apply ClaimRows.same_ids
  unfold xs
  rw [List.map_append,interval,drop_eq,drop_eq,stop,List.range'_append_1]
  have e := remaining n a H
  unfold stop at e
  congr 1
  omega

variable (M : Machine n a) (B : ClaimGame.Board n a H)

def block := (ids n a H).flatMap (Rows.row (sideGraph M B false))

def written := TerminalTags.written M B ++ block M B

def rest :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  ((List.finRange (vertexCount n a H)).drop (stop n a H)).flatMap (Rows.row X) ++
    [true] ++ putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split : output M B = written M B ++ rest M B := by
  rw [TerminalTags.split,TerminalTags.rest,schedule n a H,List.flatMap_append]
  simp only [written,block,rest,List.append_assoc]

def emit (k : Nat) := NestedAddress.scan (SeedTags.program M k).farther (RootLoop.test k)

theorem block_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0) :
    Call (0 : Position w) (offset c 6 w) (emit M k) t t true (block M (M.circle D w)) := by
  rw [block,ids,List.flatMap_assoc]
  apply scan_run _ (RootLoop.width_boundary cap.old) h
  intro i x bank
  have home := bank.valid.neighbours 5 (by decide)
  exact farther home home (SeedTags.run M cap (pair i) (time i) bank.bank)

def machine (c k : Nat) := (TerminalTags.machine M c k).chain (emit M k).runOn

theorem complete (k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      RootTags.Printed (machine M c k) c k w (written M (M.circle (deadline k w.length) w)) := by
  obtain ⟨c,all⟩ := TerminalTags.complete M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  exact ⟨cap,(h (M.circle (deadline k w.length) w)).append (fun bank => block_run M cap bank)⟩

theorem prefix_space (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take
      (written M (M.circle (height k w) w)).length) := by
  obtain ⟨c,all⟩ := complete M k
  refine ⟨_,1,machine M c k,4+7*(3*c+2),fun w => ?_⟩
  obtain ⟨d,halt,out,_,_,_,bound⟩ := (all w).2
  refine ⟨d,halt,Nat.le_trans bound (RootTags.space_bound c w),?_⟩
  change _ = (reductionWord M k w).take (written M (M.circle (height k w) w)).length
  rw [reductionWord,split,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact out

end ATL.Encoding.Listed.Relation.ChoiceGraph.SeedScan
