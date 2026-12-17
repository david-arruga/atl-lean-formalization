import ATL.Complexity.SATEnd
import ATL.Complexity.TrackProduct
import ATL.Complexity.PaintLink

/-! Four independent flags share each cell with the indexed input.
Coincident addresses require no special case in a caller. -/
namespace ATL.Complexity.SATPins
open DecisionLink DecisionSeq TickPath

inductive Key where
  | left | right | firstEnd | secondEnd
  deriving DecidableEq

abbrev Flags := Key → Bool
abbrev Pins := Key → Option Nat
abbrev alphabet := TrackProduct.size 16 21
abbrev Cell := Symbol alphabet
abbrev Store := Tape alphabet

def empty : Pins := fun _ => none

def update (p : Pins) (k : Key) (v : Option Nat) : Pins :=
  fun l => if l = k then v else p l

def flags (p : Pins) (i : Int) : Flags :=
  fun k => p k == some i.toNat && decide (0 ≤ i)

private def symbol (n : Nat) : Symbol 16 :=
  if n = 0 then .blank else .work ⟨n%16, Nat.mod_lt _ (by decide)⟩

def encode (f : Flags) : Symbol 16 :=
  let n := (f .left).toNat + 2*(f .right).toNat +
    4*(f .firstEnd).toNat + 8*(f .secondEnd).toNat
  symbol n

def decode (s : Symbol 16) : Flags :=
  let n := match s with | .work j => j.val | _ => 0
  fun k => n.testBit (match k with | .left => 0 | .right => 1 | .firstEnd => 2 | .secondEnd => 3)

theorem roundtrip (f : Flags) : decode (encode f) = f := by
  funext k
  cases k <;> unfold encode <;> cases f .left <;> cases f .right <;>
    cases f .firstEnd <;> cases f .secondEnd <;> rfl

def tags (p : Pins) : Tape 16 := fun i => encode (flags p i)
def store (p : Pins) (s : Tape 21) := TrackProduct.tape (tags p) s
def get (z : Cell) := TrackProduct.read 16 21 z
def has (k : Key) (z : Cell) := decode (get z).1 k
def value (z : Cell) := (BitTrack.read (get z).2).2

theorem flag (p : Pins) (s : Tape 21) (i : Nat) (k : Key) :
    has k (store p s i) = (p k == some i) := by
  simp [has,store,get,TrackProduct.tape,TrackProduct.unpack,tags,roundtrip,flags]

theorem data (p : Pins) (s : Tape 21) (i : Int) :
    value (store p s i) = (BitTrack.read (s i)).2 := by
  simp only [value,store,get,TrackProduct.tape,TrackProduct.unpack]

def edit (k : Key) (b : Bool) (z : Cell) : Cell :=
  TrackProduct.pack (encode fun l => if l = k then b else decode (get z).1 l) (get z).2

def write (k : Key) (b : Bool) (m : Motion) : Machine 2 alphabet where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ z := ⟨1,edit k b z,m⟩

theorem change (p : Pins) (s : Tape 21) (i : Nat) (k : Key) (b : Bool) (m : Motion)
    (old : p k = none ∨ p k = some i) :
    Call (write k b m) i (store p s) 1 true (i+m.offset)
      (store (update p k (if b then some i else none)) s) := by
  have eq : (write k b m).tick ⟨0,i,store p s⟩ =
      ⟨1,i+m.offset,store (update p k (if b then some i else none)) s⟩ := by
    simp only [Machine.tick,write,show ((0 : Fin 2) == 0) = true by rfl,if_true]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp only [ite_true,edit,store,TrackProduct.tape,get,TrackProduct.unpack,tags,roundtrip]
      apply congrArg (fun f => TrackProduct.pack (encode f) (s i))
      funext l
      by_cases e : l = k <;> cases b <;> simp [flags,update,e]
    · rw [if_neg h]
      have same : flags p j = flags (update p k (if b then some i else none)) j := by
        funext l
        by_cases e : l = k
        · subst l
          by_cases pos : 0 ≤ j
          · have ne : i ≠ j.toNat := by omega
            rcases old with o | o <;> cases b <;> simp [flags,update,o,ne]
          · simp [flags,pos]
        · simp [flags,update,e]
      simp only [store,TrackProduct.tape,tags,same]
  exact ⟨1,eq ▸ (show Path (write k b m) ⟨0,i,store p s⟩ 1 _ from step rfl),rfl⟩

end ATL.Complexity.SATPins
