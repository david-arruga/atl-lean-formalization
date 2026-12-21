import ATL.Encoding.RelationChoiceTerminal

/-! Address a state or tag vertex by a fixed offset, a multiple of
the horizon, a multiple of the pair count and a multiple of the current pair or address counter. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Addressed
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
open HardAtomPrint Root

def baseValue (n a H : Nat) (tag : Bool) :=
  2^indexWidth (vertexCount n a H) + if tag then stateCount n a H * 3 else 0

def baseCode (n a k : Nat) (tag : Bool) :=
  if tag then tagBase n a k else marker n a k

theorem base_run (fit : Root.Fits n a c k w) (r : ClaimInit.Ready c k w t 0 0)
    (tag : Bool) (bound : baseValue n a D tag < 2^W) :
    ∃ ys f, ys.length = W ∧ value ys = baseValue n a D tag ∧
      StateCount.Run c I (baseCode n a k tag) t (layout L ys t) f := by
  cases tag with
  | false =>
    obtain ⟨ds,len,val,run⟩ := load_marker fit r
    exact ⟨ds,false,len,val,run⟩
  | true => exact load_base fit r bound

structure Address where
  tag : Bool
  clock : Nat
  pairs : Nat
  stride : Nat
  bias : Nat

def Address.eval (p : Address) (n a H j : Nat) :=
  (if p.tag then stateCount n a H * 3 else 0) + p.clock * H +
    Circular.width H * p.pairs * H + p.stride * j + p.bias

def beginAt (n a k : Nat) (p : Address) :=
  Control.branch (baseCode n a k p.tag) (fun _ =>
    Control.branch (RootTarget.clockAdd k p.clock 0) (fun _ => RootChoice.scaled p.pairs k))

def indexCode (n a k : Nat) (p : Address) :=
  Control.branch (beginAt n a k p).farther (fun _ =>
    Control.branch (indexed k p.stride p.bias) (fun _ => scanner.farther))

def fieldCode (n a k : Nat) (p : Address) :=
  HardAtomPrint.seq (literal (putHeader 1 [])) (indexCode n a k p)

theorem index_run {j : Nat} (cap : Root.Fits n a c k w) (bank : Bank c k w t j)
    (p : Address) (i : Fin (vertexCount n a D)) (e : i.val = p.eval n a D j) :
    Call I J (indexCode n a k p) t t true (putIndex i []) := by
  have fit := cap.mark i
  have eq : PaddedIndex.marked i =
      baseValue n a D p.tag + p.clock * D +
        Circular.width D * p.pairs * D + p.stride * j + p.bias := by
    rw [PaddedIndex.marked,e,Address.eval,baseValue]
    omega
  rw [eq] at fit
  obtain ⟨bs,f,len,val,b⟩ := base_run cap bank.ready p.tag (by omega)
  obtain ⟨ds,g,sz,v,step⟩ := RootTarget.clock_add_run I bank.ready len p.clock 0 (by omega)
  have nz : 1 ≤ D := Nat.le_trans (Nat.le_max_left ..) (Circular.bits_spec _ _).1
  have room := Nat.le_mul_of_pos_right (Circular.width D * p.pairs) nz
  obtain ⟨zs,zl,z,prod⟩ := RootChoice.scaled_run p.pairs I bank.ready sz (by omega) (by omega)
  have one := Exec.branching (fun _ =>
    Control.branch (RootTarget.clockAdd k p.clock 0) (fun _ => RootChoice.scaled p.pairs k))
    b (Exec.branching (fun _ => RootChoice.scaled p.pairs k) step prod)
  obtain ⟨ys,u,l,y,two⟩ := indexed_run bank zl p.stride p.bias (by omega)
  have three := emit_index i I bank.ready l (by omega)
  have home := bank.valid.neighbours 4 (by decide)
  have left := farther home ((bank.valid.replace ⟨3,by decide⟩ zs zl).neighbours 4
    (by decide)) (quiet one)
  have right := farther ((bank.valid.replace ⟨3,by decide⟩ ys l).neighbours 4
    (by decide)) home three
  have arm := branch (fun _ => scanner.farther) (quiet two) right
  have all := branch (fun _ => Control.branch (indexed k p.stride p.bias)
    (fun _ => scanner.farther)) left arm
  simp only [List.nil_append] at all
  exact all

theorem field_run {j : Nat} (cap : Root.Fits n a c k w) (bank : Bank c k w t j)
    (p : Address) (i : Fin (vertexCount n a D)) (e : i.val = p.eval n a D j) :
    Call I J (fieldCode n a k p) t t true (dest i) :=
  seq_run (literal_run I J t _) (index_run cap bank p i e)

def tailCount (n a : Nat) := { Preamble.atoms n a with bias := 2 }

theorem tailCount_eq (n a H : Nat) : (tailCount n a).eval H = entryCount n a H := by
  have h := Preamble.atoms_eq n a H
  unfold tailCount Preamble.atoms StateCount.Quadratic.eval at *
  dsimp only at *
  omega

def labelCode (n a k : Nat) (loss : Bool) (d : Nat) :=
  (HardAtomPrint.seq (one loss) (HardAtomPrint.seq
    (QuadraticOutput.repeatCode k (tailCount n a) [false]) (literal (putHeader d [])))).farther

theorem label_run {j : Nat} (fit : Root.Fits n a c k w) (bank : Bank c k w t j)
    (loss : Bool) (d : Nat) :
    Call I J (labelCode n a k loss d) t t true
      ((loss :: List.replicate (entryCount n a D) false) ++ putHeader d []) := by
  have x := fit.small
  have tail := repeated bank.ready (tailCount n a) (by rw [tailCount_eq]; omega) false
  rw [tailCount_eq] at tail
  have mid := seq_run (one_run I loss G t) (seq_run tail (literal_run I G t (putHeader d [])))
  have e := bank.valid.neighbours 4 (by decide)
  exact farther e e mid

end ATL.Encoding.Listed.Relation.ChoiceGraph.Addressed
