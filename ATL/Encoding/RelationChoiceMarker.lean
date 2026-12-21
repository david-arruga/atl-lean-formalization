import ATL.Encoding.RelationChoiceRoot
import ATL.Complexity.QuadraticRepeat
import ATL.Complexity.RootComplete

/-! The marker plus a vertex index fits in the same bank as the headers.
Prepare the marker once per field and add either a fixed offset or
the starting address of the block of tags. -/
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

def Fits (n a c k : Nat) (w : Word) :=
  2 * vertexCount n a (deadline k w.length) < 2^(widthAt c w)

theorem Fits.old (h : Fits n a c k w) : Stream.ceiling n a D < 2^W := by
  have a1 : Circular.width D ≤ claims n a D := by
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < cellCount n a by
      exact Nat.mul_pos (by omega) (by omega))) (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))
  have a2 : tripleCount n a ≤ claims n a D * tripleCount n a := by
    have pos : 0 < Circular.width D := by unfold Circular.width; omega
    exact Nat.le_mul_of_pos_left _ (by omega)
  unfold Fits vertexCount stateCount entryCount at h
  unfold Stream.ceiling stateCount
  omega

theorem Fits.mark (h : Fits n a c k w) (i : Fin (vertexCount n a D)) :
    PaddedIndex.marked i < 2^W := by
  unfold Fits at h
  generalize widthAt c w = d at *
  cases d with
  | zero => rw [Nat.pow_zero] at h; have := i.isLt; omega
  | succ d => rw [Nat.pow_succ] at h; exact PaddedIndex.extra_digit i (by omega)

def marker (n a k : Nat) :=
  Control.branch ((Preamble.verticesAt n a 14).code k) (fun _ => IndexMarker.bump)

theorem load_marker (fit : Fits n a c k w) (r : ClaimInit.Ready c k w t 0 0) :
    ∃ ys, ys.length = W ∧ value ys = 2^indexWidth (vertexCount n a D) ∧
      StateCount.Run c I (marker n a k) t (layout L ys t) false := by
  have bound := fit.mark (extra n a D)
  unfold PaddedIndex.marked at bound
  obtain ⟨xs,len,val,one⟩ := (Preamble.verticesAt n a 14).load I r (by
    rw [Preamble.pred_eq]; unfold Fits at fit; omega)
  have size := (congrArg RootIndex.significant val).trans (Preamble.digits n a D)
  have pos : 0 < value xs := by
    rw [val,Preamble.pred_eq]
    have := (Preamble.sizes n a D).1
    omega
  obtain ⟨ys,sz,e,two⟩ := IndexMarker.bump_run I r.counters.valid xs len pos
    (by rw [size]; omega)
  rw [size] at e
  exact ⟨ys,sz,e,Exec.branching (fun _ => IndexMarker.bump) one two⟩

def fixed (n a k m : Nat) :=
  Control.branch (marker n a k) (fun _ =>
    Control.branch (RootTarget.add k m) (fun _ => scanner))

theorem fixed_run (fit : Fits n a c k w) (r : ClaimInit.Ready c k w t 0 0)
    (i : Fin (vertexCount n a D)) :
    Call I G (fixed n a k i.val) t t true (putIndex i []) := by
  obtain ⟨xs,len,val,one⟩ := load_marker fit r
  obtain ⟨ys,f,sz,e,two⟩ := RootTarget.add_run I r len i.val (by rw [val]; exact fit.mark i)
  rw [val] at e
  have see := emit_index i I r sz e
  have arm := branch (fun _ => scanner) (quiet two) see
  have all := branch (fun _ => Control.branch (RootTarget.add k i.val) (fun _ => scanner))
    (quiet one) arm
  simp only [List.nil_append] at all
  exact all

def slope (n a : Nat) := 3 * (cellCount n a + tripleCount n a)
def shift (n a : Nat) := 12 * cellCount n a

theorem offset_eq (n a H : Nat) :
    Circular.width H * slope n a * H + shift n a * H + (shift n a + 9) =
      stateCount n a H * 3 := by
  unfold slope shift stateCount claims challenges Circular.width
  generalize cellCount n a = C
  generalize tripleCount n a = T
  grind

def tagBase (n a k : Nat) :=
  Control.branch (marker n a k) (fun _ =>
    Control.branch (RootChoice.scaled (slope n a) k) (fun _ =>
      RootTarget.clockAdd k (shift n a) (shift n a + 9)))

theorem load_base (fit : Fits n a c k w) (r : ClaimInit.Ready c k w t 0 0)
    (cap : 2^indexWidth (vertexCount n a D) + stateCount n a D * 3 < 2^W) :
    ∃ ys f, ys.length = W ∧ value ys = 2^indexWidth (vertexCount n a D) + stateCount n a D * 3 ∧
      StateCount.Run c I (tagBase n a k) t (layout L ys t) f := by
  obtain ⟨xs,len,val,one⟩ := load_marker fit r
  have nz : 1 ≤ D := Nat.le_trans (Nat.le_max_left ..) (Circular.bits_spec _ _).1
  have room := Nat.le_mul_of_pos_right (Circular.width D * slope n a) nz
  have e := offset_eq n a D
  obtain ⟨ys,sz,v,two⟩ := RootChoice.scaled_run (slope n a) I r len (by omega) (by omega)
  obtain ⟨zs,f,zl,g,three⟩ := RootTarget.clock_add_run I r sz (shift n a) (shift n a+9) (by omega)
  exact ⟨zs,f,zl,by omega,Exec.branching (fun _ =>
    Control.branch (RootChoice.scaled (slope n a) k) (fun _ =>
      RootTarget.clockAdd k (shift n a) (shift n a + 9))) one
        (Exec.branching (fun _ => RootTarget.clockAdd k (shift n a) (shift n a+9)) two three)⟩

end ATL.Encoding.Listed.Relation.ChoiceGraph.Root
