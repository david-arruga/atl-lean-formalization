import ATL.Encoding.RelationChoiceMarker

/-! A group contains the fixed symbol and control loops for one tape
address. The address loop uses slot four of the six-register bank. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Root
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
open HardAtomPrint RootSuccessors

def scale (n a : Nat) := 3 * ((3+a)*n)
def tail (b : Bool) (s : Fin (3+a)) (q : Fin n) :=
  3*(n*s.val + q.val) + if b then 2 else 0

def endpoint (b : Bool) (i : Circular.Index H) (s : Fin (3+a)) (q : Fin n) :=
  target (n := n) (a := a) (H := H) b (moveId i s q)

theorem number (b : Bool) (i : Circular.Index H) (s : Fin (3+a)) (q : Fin n) :
    PaddedIndex.marked (endpoint b i s q) =
      2^indexWidth (vertexCount n a H) + stateCount n a H * 3 +
        scale n a * i.val + tail b s q := by
  rw [PaddedIndex.marked,endpoint,target_val,move_number,scale,tail]
  rw [Nat.mul_add 3,Nat.mul_assoc 3 ((3+a)*n)]
  omega

def writeIndex (k : Nat) (b : Bool) (s : Fin (3+a)) (q : Fin n) :=
  Control.branch (tagBase n a k).farther (fun _ =>
    Control.branch (indexed k (scale n a) (tail b s q)) (fun _ => scanner.farther))

theorem writeIndex_run (cap : Fits n a c k w) (b : Bool)
    (i : Circular.Index D) (bank : Bank c k w t i.val)
    (s : Fin (3+a)) (q : Fin n) :
    Call I J (writeIndex k b s q) t t true (putIndex (endpoint b i s q) []) := by
  have fit := cap.mark (endpoint b i s q)
  rw [number] at fit
  obtain ⟨ds,f,len,val,one⟩ := load_base cap bank.ready (by omega)
  obtain ⟨ys,g,sz,v,two⟩ := indexed_run bank len (scale n a) (tail b s q) (by rwa [val])
  rw [val,← number] at v
  have three := emit_index _ I bank.ready sz v
  have home := bank.valid.neighbours 4 (by decide)
  have left := farther home ((bank.valid.replace ⟨3,by decide⟩ ds len).neighbours 4
    (by decide)) (quiet one)
  have right := farther ((bank.valid.replace ⟨3,by decide⟩ ys sz).neighbours 4
    (by decide)) home three
  have arm := branch (fun _ => scanner.farther) (quiet two) right
  have all := branch (fun _ => Control.branch (indexed k (scale n a) (tail b s q))
    (fun _ => scanner.farther)) left arm
  simp only [List.nil_append] at all
  exact all

def sendGroup (n a k : Nat) (b : Bool) :=
  series (fun s => series (fun q => HardAtomPrint.seq (literal (putHeader 1 []))
    (writeIndex (a := a) k b s q)) (List.finRange n)) (List.finRange (3+a))

def chunk (n a : Nat) (b : Bool) (i : Circular.Index H) :=
  (List.finRange (3+a)).flatMap fun s =>
    (List.finRange n).flatMap fun q => dest (endpoint (a := a) b i s q)

theorem groups (n a H : Nat) (b : Bool) :
    destinations n a H b = (List.finRange (Circular.width H)).flatMap (chunk n a b) := by
  rw [destinations,← ordered,movesInOrder]
  simp only [List.flatMap_assoc,List.flatMap_map]
  rfl

theorem sendGroup_run (cap : Fits n a c k w) (b : Bool) :
    RootLoop.Emits c k w (sendGroup n a k b) (chunk (H := D) n a b) := by
  intro i x bank
  unfold sendGroup chunk
  apply series_run
  intro s
  apply series_run
  intro q
  exact seq_run (literal_run I J x _) (writeIndex_run cap b i bank s q)

def allEdges (n a k : Nat) (b : Bool) :=
  RootLoop.walk (sendGroup n a k b) (RootLoop.test k)

theorem allEdges_run (cap : Fits n a c k w) (b : Bool) (bank : Bank c k w t 0) :
    Call I J (allEdges n a k b) t t true (destinations n a D b) := by
  rw [groups]
  exact RootLoop.run_with (sendGroup_run cap b) (RootLoop.width_boundary cap.old) bank

end ATL.Encoding.Listed.Relation.ChoiceGraph.Root
