import ATL.Encoding.RelationChoiceSeven

/-! Each terminal has one choice. Its indexed question returns to
the right pin of that same choice, including for Lose. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "I" => (0 : Position w)
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed
open StateRows RootSuccessors
open Questions NestedAddress
local notation "P" => offset c 6 w

def index (n a H : Nat) (loss : Bool) : Fin (menu (Terminal.state n a H loss)) :=
  ⟨0,by cases loss <;> exact Nat.zero_lt_one⟩

theorem decoded (n a H : Nat) (loss : Bool) :
    (ClaimGame.choices (Terminal.state n a H loss)).decode (index n a H loss) =
      Terminal.sole n a H loss := by
  cases loss <;> rfl

theorem right (n a H : Nat) (loss : Bool) :
    let s := Terminal.state n a H loss
    let u := index n a H loss
    reply s u u = Pins.source s (Terminal.sole n a H loss) true := by
  simp only [reply,decoded,beq_self_eq_true]

def ids (n a H : Nat) (loss : Bool) :=
  let s := Terminal.state n a H loss
  let i := Terminal.sole n a H loss
  [Pins.source s i false,Pins.source s i true,Questions.source s (index n a H loss)]

theorem interval (n a H : Nat) (loss : Bool) :
    (ids n a H loss).map Fin.val = List.range' (RootTags.stop n a H + 3*loss.toNat) 3 := by
  simp only [ids,List.map_cons,List.map_nil,Pins.source_val,Questions.source_val,
    tagId,decoded,Terminal.tag_val,RootTags.stop]
  simp [List.range'] <;> omega

def stop (n a H : Nat) := RootTags.stop n a H + 6

theorem schedule (n a H : Nat) :
    let xs := List.finRange (vertexCount n a H)
    xs.drop (RootTags.stop n a H) =
      ids n a H false ++ ids n a H true ++ xs.drop (stop n a H) := by
  intro xs
  apply ClaimRows.same_ids
  unfold xs
  rw [List.map_append,List.map_append,interval,interval,drop_eq,drop_eq,stop]
  simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  rw [List.range'_append_1,List.range'_append_1]
  unfold vertexCount RootTags.stop tagStart entryCount
  congr 1
  omega

variable (M : Machine n a) (B : ClaimGame.Board n a H)

theorem question (loss : Bool) :
    let s := Terminal.state n a H loss
    Rows.row (sideGraph M B false) (Questions.source s (index n a H loss)) =
      ((false :: List.replicate (entryCount n a H) false) ++ putHeader 1 []) ++
        dest (Pins.source s (Terminal.sole n a H loss) true) := by
  intro s
  have one : List.finRange (menu s) = [index n a H loss] := by
    cases loss <;> rfl
  have size : menu s = 1 := by cases loss <;> rfl
  rw [Questions.row_eq,one,List.flatMap_cons,List.flatMap_nil,List.append_nil,right]
  rw [size]

def ask (n a k : Nat) (loss : Bool) :=
  HardAtomPrint.seq (labelCode n a k false 1)
    (fieldCode n a k (plus (Terminal.address n a loss false) 1))

theorem ask_run (cap : Root.Fits n a c k w) (bank : Bank c k w t 0)
    (board : ClaimGame.Board n a D) (loss : Bool) :
    Call I J (ask n a k loss) t t true (Rows.row (sideGraph M board false)
      (Questions.source (Terminal.state n a D loss) (index n a D loss))) := by
  rw [question]
  refine seq_run (label_run cap bank false 1) (Addressed.field_run cap bank _ _ ?_)
  rw [plus_eq,← Terminal.address_eq,Terminal.target_val,Pins.source_val,Terminal.tag_val]
  simp [tagStart,Nat.add_assoc]

def emit (n a k : Nat) (loss : Bool) :=
  let pinCode := fun b => Pins.writePin n a k (Pins.terminalBand n a loss)
    (Pins.terminalAddress loss b)
  (HardAtomPrint.seq (pinCode false) (HardAtomPrint.seq (pinCode true) (ask n a k loss))).farther

theorem three_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0)
    (board : ClaimGame.Board n a D) (loss : Bool) :
    Call I P (emit n a k loss) t t true
      ((ids n a D loss).flatMap (Rows.row (sideGraph M board false))) := by
  simp only [ids,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have home := h.valid.neighbours 5 (by decide)
  have pinCode := Pins.terminal_run M cap board h.bank loss
  exact farther home home (seq_run (pinCode false)
    (seq_run (pinCode true) (ask_run M cap h.bank board loss)))

def block (loss : Bool) := (ids n a H loss).flatMap (Rows.row (sideGraph M B false))

def written := RootTags.written M B ++ block M B false ++ block M B true

def rest :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  ((List.finRange (vertexCount n a H)).drop (stop n a H)).flatMap (Rows.row X) ++
    [true] ++ putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split : output M B = written M B ++ rest M B := by
  rw [RootTags.split,RootTags.rest,schedule n a H,List.flatMap_append,List.flatMap_append]
  simp only [written,block,rest,List.append_assoc]

theorem claim_pin (q : Fin (PairTraversal.count H)) (x : Fin (cellCount n a))
    (u : Fin (menu (StateRows.claim (n := n) (a := a) q x))) (b : Bool) :
    (Pins.source (StateRows.claim (n := n) (a := a) q x) ((ClaimGame.choices (StateRows.claim (n := n) (a := a) q x)).decode u) b).val =
      stop n a H + 3 * (tripleCount n a * (cellCount n a*q.val+x.val) + u.val) + b.toNat := by
  rw [Pins.source_val]
  change tagStart n a H + (3 * tagId (StateRows.claim (n := n) (a := a) q x) u + b.toNat) = _
  rw [claim_tag,stop,RootTags.stop]
  omega

def machine (c k : Nat) :=
  ((RootTags.machine M c k).chain (emit n a k false).runOn).chain (emit n a k true).runOn

theorem complete (k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      ∀ board : ClaimGame.Board n a (deadline k w.length),
        RootTags.Printed (machine M c k) c k w (written M board) := by
  obtain ⟨c,all⟩ := RootTags.complete M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  exact ⟨cap,fun board => ((h board).append (fun bank => three_run M cap bank board false)).append
    (fun bank => three_run M cap bank board true)⟩

theorem prefix_space (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take
      (written M (M.circle (height k w) w)).length) := by
  obtain ⟨c,all⟩ := complete M k
  refine ⟨_,1,machine M c k,4+7*(3*c+2),fun w => ?_⟩
  obtain ⟨d,halt,out,_,_,_,bound⟩ := (all w).2 (M.circle (height k w) w)
  refine ⟨d,halt,Nat.le_trans bound (RootTags.space_bound c w),?_⟩
  change _ = (reductionWord M k w).take (written M (M.circle (height k w) w)).length
  rw [reductionWord,split,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact out

end ATL.Encoding.Listed.Relation.ChoiceGraph.TerminalTags
