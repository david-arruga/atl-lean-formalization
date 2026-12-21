import ATL.Encoding.RelationChoiceTerminalRun

/-! A uniform block of three state vertices. The same schedule handles
existential claims and universal challenges. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows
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
open Addressed HardAtomPrint

def point (s : Node n a H) (i : Fin 3) : Point n a H :=
  if i = 0 then base s false else if i = 1 then base s true else ask s none

def idAt (s : Node n a H) (i : Fin 3) := (numberedVertices n a H).encode (point s i)

theorem id_val (s : Node n a H) (i : Fin 3) :
    (idAt s i).val = 3*((states n a H).encode s).val + i.val := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

def extra (all : Bool) (i : Fin 3) := !all && i == 0

def offsetAt (all : Bool) (i : Fin 3) :=
  if i = 2 then 0 else if all then i.val else 2

def sendTo (s : Node n a H) (all : Bool) (i : Fin 3) (u : Fin (menu s)) :=
  let v := (ClaimGame.choices s).decode u
  (numberedVertices n a H).encode
    (if i = 2 then pin s v false else if all then pin s v (decide (i = 1)) else ask s (some v))

theorem send_val (s : Node n a H) (all : Bool) (i : Fin 3) (u : Fin (menu s)) :
    (sendTo s all i u).val = stateCount n a H*3 +
      (3*((tags n a H).encode ⟨s,(ClaimGame.choices s).decode u⟩).val + offsetAt all i) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases all <;> rcases this with rfl | rfl | rfl <;> rfl

def neighboursAt (s : Node n a H) (all : Bool) (i : Fin 3) :=
  (if extra all i then [idAt s 2] else []) ++
    (List.finRange (menu s)).map (sendTo s all i)

def fields (s : Node n a H) (all : Bool) (i : Fin 3) :=
  (false :: List.replicate (entryCount n a H) false) ++
    putHeader (menu s + if extra all i then 1 else 0) [] ++
    (if extra all i then dest (idAt s 2) else []) ++
    (List.finRange (menu s)).flatMap (fun j => dest (sendTo s all i j))

def triple (s : Node n a H) (all : Bool) :=
  (List.finRange 3).flatMap (fields s all)

variable (M : Machine n a) (B : ClaimGame.Board n a H)

theorem edges (s : Node n a H) (i : Fin 3) :
    (sideGraph M B false).next (idAt s i) = neighboursAt s (owner s == 1) i := by
  simp only [sideGraph,graph,idAt,Numbering.decode_encode]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases h : (owner s == 1) <;> rcases this with rfl | rfl | rfl <;>
    simp [point,neighbours,neighboursAt,extra,arena,h,offers,List.finRange,
      List.map_ofFn,idAt] <;> rfl

theorem neutral (s : Node n a H) (safe : s ≠ .lose) (i : Fin 3) :
    ((sideGraph M B false).labels (idAt s i)).toList =
      false :: List.replicate (entryCount n a H) false := by
  simp only [sideGraph,graph,idAt,Numbering.decode_encode]
  rw [← Terminal.base_label (n := n) (a := a) (H := H)]
  have l : label (arena M B) (point s i) = (false,none) := by
    unfold point
    split
    · rfl
    split
    · simp [label,arena,safe]
    · rfl
  rw [l]

theorem row_eq (s : Node n a H) (safe : s ≠ .lose) (i : Fin 3) :
    row (sideGraph M B false) (idAt s i) = fields s (owner s == 1) i := by
  rw [Rows.row,neutral M B s safe,edges,neighboursAt,fields]
  cases h : extra (owner s == 1) i <;> simp [List.flatMap_map,List.append_assoc,Nat.add_comm]

/-- The state field points to the unindexed question. The tag field
points to the first left pin. Both use the current pair counter. -/
structure Plan where
  question : Address
  first : Address

def plus (p : Address) (z : Nat) : Address := {p with bias := p.bias+z}

theorem plus_eq (p : Address) (z n a H j : Nat) :
    (plus p z).eval n a H j = p.eval n a H j + z := by
  simp only [plus,Address.eval,Nat.add_assoc]
  rfl

structure Correct (p : Plan) (s : Node n a H) (j : Nat) : Prop where
  ask : (idAt s 2).val = p.question.eval n a H j
  pins : ∀ u : Fin (menu s),
    stateCount n a H*3 + 3*((tags n a H).encode ⟨s,(ClaimGame.choices s).decode u⟩).val =
      p.first.eval n a H j + 3*u.val

def pick (p : Plan) (all : Bool) (i : Fin 3) (u : Nat) :=
  plus p.first (3*u + offsetAt all i)

theorem pick_eq {p : Plan} {s : Node n a H} {j : Nat} (ok : Correct p s j)
    (all : Bool) (i : Fin 3) (u : Fin (menu s)) :
    (sendTo s all i u).val = (pick p all i u.val).eval n a H j := by
  rw [send_val,pick,plus_eq,← Nat.add_assoc,ok.pins,Nat.add_assoc]

def optional (n a k : Nat) (p : Plan) (yes : Bool) :=
  if yes then fieldCode n a k p.question else pureFlag true

def program (n a k d : Nat) (p : Plan) (all : Bool) (i : Fin 3) :=
  HardAtomPrint.seq (HardAtomPrint.seq
    (labelCode n a k false (d + if extra all i then 1 else 0))
    (optional n a k p (extra all i)))
    (series (fun u => fieldCode n a k (pick p all i u.val)) (List.finRange d))

variable {j : Nat} {s : Node n a (deadline k w.length)} {p : Plan}

theorem optional_run (cap : Root.Fits n a c k w) (bank : Bank c k w t j)
    (ok : Correct p s j) (yes : Bool) :
    Call I J (optional n a k p yes) t t true (if yes then dest (idAt s 2) else []) := by
  cases yes with
  | false => exact quiet (pure_exec true (Nat.le_refl J))
  | true => exact Addressed.field_run cap bank p.question _ ok.ask

theorem program_run (cap : Root.Fits n a c k w) (bank : Bank c k w t j)
    (ok : Correct p s j) (all : Bool) (i : Fin 3) :
    Call I J (program n a k (menu s) p all i) t t true (fields s all i) :=
  seq_run (seq_run (label_run cap bank _ _) (optional_run cap bank ok (extra all i)))
    (series_run _ _ _ (fun u => Addressed.field_run cap bank _ _ (pick_eq ok all i u)))

def three (n a k d : Nat) (p : Plan) (all : Bool) :=
  series (program n a k d p all) (List.finRange 3)

theorem three_run (cap : Root.Fits n a c k w) (bank : Bank c k w t j)
    (ok : Correct p s j) (all : Bool) :
    Call I J (three n a k (menu s) p all) t t true (triple s all) :=
  series_run _ _ _ (program_run cap bank ok all)

end ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows
