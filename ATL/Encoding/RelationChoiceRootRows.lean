import ATL.Encoding.RelationChoiceGroup

/-! A common routine for each root row. The additional successor in
the first row is the unindexed question, vertex two. -/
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
open HardAtomPrint QuadraticOutput

def arity (n a : Nat) (first : Bool) : StateCount.Quadratic :=
  ⟨0,4*((3+a)*n),if first then 1 else 0⟩

theorem arity_eq (n a H : Nat) (first : Bool) :
    (arity n a first).eval H = rootCount n a H + if first then 1 else 0 := by
  simp only [arity,StateCount.Quadratic.eval,rootCount,Circular.width,Nat.zero_mul,Nat.zero_add]
  grind

theorem Fits.small (h : Fits n a c k w) :
    entryCount n a D + 1 < 2^W ∧ rootCount n a D + 1 < 2^W := by
  have g := (Preamble.sizes n a D).2
  unfold Fits at h
  have e : rootCount n a D ≤ entryCount n a D := by unfold entryCount; omega
  omega

theorem repeated (r : ClaimInit.Ready c k w t 0 0) (p : StateCount.Quadratic)
    (fit : p.eval D < 2^W) (b : Bool) :
    Call I G (repeatCode k p [b]) t t true (List.replicate (p.eval D) b) := by
  have e (m : Nat) : (List.replicate m [b]).flatten = List.replicate m b := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_succ]; rfl
  simpa only [e] using copies r p [b] fit I

def plain (n a k : Nat) (first : Bool) :=
  HardAtomPrint.seq (repeatCode k (Preamble.atoms n a) [false])
    (HardAtomPrint.seq (repeatCode k (arity n a first) [true]) (one false))

theorem plain_run (fit : Fits n a c k w) (r : ClaimInit.Ready c k w t 0 0) (first : Bool) :
    Call I G (plain n a k first) t t true
      (List.replicate (entryCount n a D+1) false ++
        putHeader (rootCount n a D + if first then 1 else 0) []) := by
  obtain ⟨x,y⟩ := fit.small
  have lab := repeated r (Preamble.atoms n a) (by rwa [Preamble.atoms_eq]) false
  have deg := repeated r (arity n a first) (by rw [arity_eq]; split <;> omega) true
  rw [Preamble.atoms_eq] at lab
  rw [arity_eq] at deg
  have bits (m : Nat) : List.replicate m true ++ [false] = putHeader m [] := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.cons_append,ih,putHeader]
  have out := seq_run deg (one_run I false G t)
  rw [bits] at out
  exact seq_run lab out

def special (n a k : Nat) (first : Bool) :=
  if first then HardAtomPrint.seq (literal (putHeader 1 [])) (fixed n a k 2)
  else pureFlag true

theorem special_run (fit : Fits n a c k w) (r : ClaimInit.Ready c k w t 0 0) (first : Bool) :
    Call I G (special n a k first) t t true (if first then dest (extra n a D) else []) := by
  cases first with
  | false => exact quiet (pure_exec true (Nat.le_refl G))
  | true =>
    have e := fixed_run fit r (extra n a D)
    rw [extra_val] at e
    exact seq_run (literal_run I G t (putHeader 1 [])) e

def program (n a k : Nat) (first question : Bool) :=
  HardAtomPrint.seq (HardAtomPrint.seq (plain n a k first) (special n a k first)).farther
    (allEdges n a k question)

theorem run (fit : Fits n a c k w) (bank : Bank c k w t 0) (first question : Bool) :
    Call I J (program n a k first question) t t true (fields n a D first question) := by
  have e := bank.valid.neighbours 4 (by decide)
  have f := seq_run (plain_run fit bank.ready first) (special_run fit bank.ready first)
  exact seq_run (farther e e f) (allEdges_run fit question bank)

def threeRows (n a k : Nat) :=
  HardAtomPrint.seq (HardAtomPrint.seq (program n a k true true) (program n a k false true))
    (program n a k false false)

theorem threeRows_run (fit : Fits n a c k w) (bank : Bank c k w t 0) :
    Call I J (threeRows n a k) t t true (block n a D) :=
  seq_run (seq_run (run fit bank true true) (run fit bank false true))
    (run fit bank false false)

end ATL.Encoding.Listed.Relation.ChoiceGraph.Root
