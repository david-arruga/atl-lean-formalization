import ATL.Encoding.RelationStackIndex

/-! A compositional interface for the remaining preparation stages.
The data at an interface is a mathematical specification. Only the
finite controller and its rules are used to compute. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

variable {Q R I J : Type}

abbrev FiniteCode (Q : Type) := Σ n, Numbering Q n

def sumCode (a : FiniteCode Q) (b : FiniteCode R) : FiniteCode (Q ⊕ R) :=
  ⟨_,a.2.sum b.2⟩

abbrev controlType (_ : Controller Q I) := Q

def indexCode (back : Bool) : FiniteCode (controlType (fromIndex back)) := by
  repeat' first
    | exact ⟨_,Numbering.unit⟩
    | exact ⟨_,Numbering.fin _⟩
    | exact ⟨_,bitCode⟩
    | exact ⟨_,pcCode⟩
    | exact ⟨_,copyCode⟩
    | apply sumCode

def iterCode : Numbering IterLane 23 :=
  ((Numbering.fin 15).sum (Numbering.fin 5)).sum (Numbering.fin 3)

structure Suffix (I : Type) (K : Nat) (back : Bool) where
  State : Type
  states : FiniteCode State
  device : Controller State I
  input : Instance → Data I
  budget : Nat → Nat
  poly : Pipeline.Polynomial budget
  correct : ∀ z : Instance, z.left.players.val ≤ K → legal z →
    ∃ d ≤ budget (pair.bits z).length,
      First device device.start (input z) d (VM.decision z back)

def indexSuffix (K : Nat) (back : Bool) : Suffix IterLane K back where
  State := controlType (fromIndex back)
  states := indexCode back
  device := fromIndex back
  input := indexedData
  budget := suffixBudget K
  poly := suffix_polynomial K
  correct z cap _ := ⟨_,by have h := index_bound z back K cap; omega,index_first z back⟩

variable {K : Nat} {back : Bool} (T : Suffix I K back)

def padded (f : Instance → Data J) : Suffix (I ⊕ J) K back where
  State := T.State
  states := T.states
  device := extendControl T.device
  input z := joinData (T.input z) (f z)
  budget := T.budget
  poly := T.poly
  correct z cap ok := by
    obtain ⟨d,h,g⟩ := T.correct z cap ok
    exact ⟨d,h,extended_first g (f z)⟩

def prepend (A : Stage Q T.State I) (pc : FiniteCode Q) (input : Instance → Data I)
    (price : Nat → Nat) (bound : Pipeline.Polynomial price)
    (path : ∀ z : Instance, z.left.players.val ≤ K → legal z →
      ∃ d ≤ price (pair.bits z).length,
        Transfer A A.start (input z) d T.device.start (T.input z)) :
    Suffix I K back where
  State := Q ⊕ T.State
  states := sumCode pc T.states
  device := chain A T.device
  input := input
  budget n := price n + T.budget n
  poly := .add bound T.poly
  correct z cap ok := by
    obtain ⟨d,h,g⟩ := path z cap ok
    obtain ⟨e,b,f⟩ := T.correct z cap ok
    exact ⟨_,Nat.add_le_add h b,transfer _ _ g f⟩

variable (A : Stage Q T.State I)

def Feeds (w : Word) (d : Nat) :=
  let s := initialData (chain A T.device) w
  match Validation.permitted K w with
  | none => Reject A A.start s d
  | some z => Transfer A A.start s d T.device.start (T.input z)

theorem fed_run {w : Word} {d : Nat} (h : Feeds T A w d) :
    ∃ t ≤ d + T.budget w.length, ∃ b,
      First (chain A T.device) (chain A T.device).start (initialData (chain A T.device) w) t b ∧
        (b = true ↔ ChoiceGraph.language K back w) := by
  unfold Feeds at h
  have eq := Pipeline.observed K back w
  unfold Pipeline.target at eq
  unfold ChoiceGraph.language
  rw [← eq]
  cases e : Validation.permitted K w with
  | none =>
    rw [e] at h
    exact ⟨d,Nat.le_add_right ..,false,rejected _ h,by simp [Pipeline.result]⟩
  | some z =>
    rw [e] at h
    obtain ⟨word,cap,ok⟩ := (Validation.permitted_iff ..).mp e
    obtain ⟨t,le,g⟩ := T.correct z cap ok
    rw [← word] at le
    refine ⟨_,Nat.add_le_add_left le d,_,transfer _ _ h g,?_⟩
    change _ ↔ Physical.scan (Physical.place [VM.decision z back]) = _
    rw [Physical.top]
    simp

theorem inP_of_feed (pc : FiniteCode Q) (lanes : FiniteCode I)
    (ok : Aligned (chain A T.device)) (price : Nat → Nat) (poly : Pipeline.Polynomial price)
    (gen : ∀ w : Word, ∃ d ≤ price w.length, Feeds T A w d) :
    InP (ChoiceGraph.language K back) := by
  obtain ⟨k,bound⟩ := Pipeline.dominates (Pipeline.Polynomial.add poly T.poly)
  apply membership _ ok _ k _ (pc.2.sum T.states.2) lanes.2
  intro w
  obtain ⟨d,h,g⟩ := gen w
  obtain ⟨t,b,r⟩ := fed_run T A g
  exact ⟨t,Nat.le_trans b (Nat.le_trans (Nat.add_le_add_right h _) (bound w.length)),r⟩

end ATL.Encoding.Listed.Relation.StackSweep
