import ATL.Complexity.SATKeep

/-! Four independent output bits share one extra track. Every call
starts and finishes on the same mark, including a false decision. -/
namespace ATL.Complexity.SATStamp
open Encoding SATPins DecisionLink DecisionSeq SATVirtual SATSite

abbrev size := TrackProduct.size 16 SATFlags.space
abbrev view := TrackProduct.plain 16 SATFlags.space
abbrev Row := Key → Bool
abbrev Rows := Int → Row
def blank : Rows := fun _ _ => false
def index : Kind → Key
  | .plain => .left
  | .negative => .right
  | .step => .firstEnd
  | .negStep => .secondEnd

def alter (r : Row) (k : Kind) (b : Bool) : Row :=
  fun l => if l = index k then b else r l
def stamp (a : Rows) (i : Nat) (k : Kind) (b : Bool) : Rows :=
  fun j => if j = i then alter (a j) k b else a j

def board (a : Rows) (v : Tape SATFlags.space) :=
  TrackProduct.joinTape view (fun j => SATPins.encode (a j)) v

def put (k : Kind) (b : Bool) : Machine 2 size where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ z :=
    let cell := TrackProduct.read 16 SATFlags.space z
    ⟨1,TrackProduct.pack (SATPins.encode (alter (decode cell.1) k b)) cell.2,.stay⟩

def one (k : Kind) := PaintLink.choose (put k) (TrackProduct.lift view (SATKeep.machine k))
def node := follow (one .plain) (follow (one .negative) (follow (one .step) (one .negStep)))

theorem write (v : Tape SATFlags.space) (a : Rows) (i : Nat) (k : Kind) (b : Bool) :
    Call (put k b) i (board a v) 1 true i (board (stamp a i k b) v) := by
  have eq : (put k b).tick ⟨0,i,board a v⟩ = ⟨1,i,board (stamp a i k b) v⟩ := by
    simp [Machine.tick,put,Motion.offset,board,TrackProduct.joinTape,view,TrackProduct.plain,
      TrackProduct.unpack,roundtrip]
    funext j
    simp only [TrackProduct.joinTape,stamp]
    split <;> simp_all
  refine ⟨1,?_,rfl⟩
  rw [← eq]
  exact TickPath.step rfl

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)
local notation "v" => SATPrior.tape x

def set (a : Rows) (i : Nat) (k : Kind) := stamp a i k (SATKeep.bit x i k)
def row (a : Rows) (i : Nat) :=
  set x (set x (set x (set x a i .plain) i .negative) i .step) i .negStep

theorem single (pos : 0 < x.players) (a : Rows) (i : Nat) (m : Mark x i) (k : Kind) :
    ∃ t ≤ SATKeep.budget B+1, Call (one k) i (board a v) t true i (board (set x a i k) v) := by
  obtain ⟨_,le,path⟩ := SATKeep.call x pos i m k
  exact ⟨_,Nat.add_le_add_right le _,PaintLink.call (put k)
    (TrackProduct.call view (fun j => SATPins.encode (a j)) path) (write v a i k _)⟩

theorem four (pos : 0 < x.players) (a : Rows) (i : Nat) (m : Mark x i) :
    ∃ t ≤ 4*(SATKeep.budget B+1), Call node i (board a v) t true i (board (row x a i) v) := by
  let b := set x a i .plain
  let c := set x b i .negative
  let d := set x c i .step
  obtain ⟨_,ha,pa⟩ := single x pos a i m .plain
  obtain ⟨_,hb,pb⟩ := single x pos b i m .negative
  obtain ⟨_,hc,pc⟩ := single x pos c i m .step
  obtain ⟨_,hd,pd⟩ := single x pos d i m .negStep
  exact ⟨_,by omega,pass pa (pass pb (pass pc pd))⟩

theorem read (a : Rows) (i j : Nat) (k : Kind) :
    row x a i j (index k) = if j = i then SATKeep.bit x i k else a j (index k) := by
  by_cases h : j = i
  · subst j; cases k <;> simp [row,set,stamp,alter,index]
  · simp [row,set,stamp,Int.ofNat_inj,h]

end ATL.Complexity.SATStamp
