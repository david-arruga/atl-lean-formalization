import ATL.Encoding.RelationChoicePins

/-! Indexed questions select the right pin exactly at the chosen
menu position. All other replies use left pins, in menu order. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Questions
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "W" => widthAt c w
local notation "I" => (0 : Position w)
local notation "L" => offset c 3 w
local notation "G" => offset c 4 w
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed
open StateRows RootSuccessors

def source (s : Node n a H) (u : Fin (menu s)) :=
  (numberedVertices n a H).encode (ask s (some ((ClaimGame.choices s).decode u)))

theorem source_val (s : Node n a H) (u : Fin (menu s)) :
    (source s u).val = tagStart n a H + (3*tagId s u + 2) := rfl

def reply (s : Node n a H) (u v : Fin (menu s)) :=
  Pins.source s ((ClaimGame.choices s).decode v) (u == v)

theorem reply_val (s : Node n a H) (u v : Fin (menu s)) :
    (reply s u v).val = tagStart n a H + (3*tagId s v + (u == v).toNat) :=
  Pins.source_val ..

variable (M : Machine n a) (B : ClaimGame.Board n a H)

theorem mark (s : Node n a H) (u v : Fin (menu s)) :
    (arena M B).mark s ((ClaimGame.choices s).decode u) ((ClaimGame.choices s).decode v) =
      (u == v) := by
  rw [Bool.eq_iff_iff,(arena M B).exactMark,beq_iff_eq]
  exact ⟨fun h => by simpa using congrArg (ClaimGame.choices s).encode h,
    fun h => by rw [h]⟩

theorem row_eq (s : Node n a H) (u : Fin (menu s)) :
    Rows.row (sideGraph M B false) (source s u) =
      ((false :: List.replicate (entryCount n a H) false) ++ putHeader (menu s) []) ++
        (List.finRange (menu s)).flatMap (fun v => dest (reply s u v)) := by
  rw [← List.flatMap_map (f := reply s u) (g := dest)]
  simp only [source,Rows.row,sideGraph,graph,Numbering.decode_encode,label,neighbours,
    Terminal.base_label,offers,List.length_ofFn,List.finRange,
    List.map_ofFn,Function.comp_def,flag,mark,List.append_assoc]
  rfl

def address (p : Plan) (u v : Nat) := plus p.first (3*v+(u == v).toNat)

theorem address_eq {p : Plan} {j : Nat} {s : Node n a H} (ok : Correct p s j)
    (u v : Fin (menu s)) : (reply s u v).val = (address p u.val v.val).eval n a H j := by
  rw [reply_val,address,plus_eq,tagStart,tagId,← Nat.add_assoc,ok.pins]
  have e : (u == v) = (u.val == v.val) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,Fin.ext_iff]
  rw [e,Nat.add_assoc]

def fixedMenu (n a k d : Nat) (p : Plan) (u : Nat) :=
  HardAtomPrint.seq (labelCode n a k false d)
    (series (fun v => fieldCode n a k (address p u v.val)) (List.finRange d))

theorem fixed_run {j : Nat} {s : Node n a D} {p : Plan}
    (cap : Root.Fits n a c k w) (bank : Bank c k w t j) (board : ClaimGame.Board n a D)
    (ok : Correct p s j) (u : Fin (menu s)) :
    Call I J (fixedMenu n a k (menu s) p u.val) t t true
      (Rows.row (sideGraph M board false) (source s u)) := by
  rw [row_eq]
  exact seq_run (label_run cap bank false _) (series_run _ _ _ (fun v =>
    Addressed.field_run cap bank _ _ (address_eq ok u v)))

end ATL.Encoding.Listed.Relation.ChoiceGraph.Questions
